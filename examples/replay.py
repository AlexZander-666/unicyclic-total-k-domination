"""Cold replay of exactly the authorized six tests, using only the standard library.

The certificate reader below does not import either the solver or the oracle.
All subprocesses run sequentially. Python assertions are required.
"""
from pathlib import Path
from collections import Counter
from itertools import product
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O")


def read_out(name, data=b''):
    return subprocess.run(
        [sys.executable, "-E", "-s", "-B", str(HERE / name)], cwd=HERE, check=True,
        input=data, stdout=subprocess.PIPE
    ).stdout


def validate(graph, doc):
    # Rebuild the two oriented incidences of every input edge, without
    # consulting any row sets or adjacency lists from the solver.
    n = graph['n']
    assert doc['n'] == n and doc['edges'] == graph['edges']
    assert doc['k'] == graph.get('k', 2)
    assert type(n) is int and n >= 3 and len(graph['edges']) == n
    arcs = set()
    for u, v in graph['edges']:
        assert type(u) is type(v) is int and 0 <= u < n and 0 <= v < n and u != v
        assert (u, v) not in arcs
        arcs.update(((u, v), (v, u)))
    vertices = set(range(n))
    reached = {0}
    while True:
        new = reached | {v for u, v in arcs if u in reached}
        if reached == new:
            break
        reached = new
    assert reached == vertices
    rows, cols = vertices.copy(), vertices.copy()
    fixed, zeros = set(), set()
    states = []

    def snapshot():
        return [{str(r): sorted(v for u, v in arcs if u == r and v in cols)
                 for r in rows}, sorted(cols)]

    # Enumerate the applicable local rules, and take the lexicographic
    # minimum of (priority, chosen vertex). Retain states for inverse checks.
    for s in doc['steps']:
        assert snapshot() == s['before']
        A = {u: {v for r, v in arcs if u == r and v in cols} for u in rows}
        B = {v: {u for u, c in arcs if v == c and u in rows} for v in cols}
        assert all(A.values())
        choices = [(1, c, 'idle', None, c, None) for c in cols if not B[c]]
        for r in rows:
            if len(A[r]) == 1:
                c, = A[r]
                alone = len(B[c]) == 1
                choices.append((2 if alone else 3, r, 'single' if alone else 'forced', r, c, None))
        for c in cols:
            if len(B[c]) == 1:
                r, = B[c]
                if len(A[r]) > 1:
                    choices.append((4, c, 'transfer', r, c, min(A[r] - {c})))
        assert choices
        _, _, mode, r, c, b = min(choices)
        assert (s['mode'], s['row'], s['column'], s['receiver']) == (mode, r, c, b)
        force = mode in ('forced', 'single')
        removed = B[c] if force else set()
        assert s['removed_rows'] == sorted(removed)
        assert s['touched_rows'] == sorted(B[c] | B.get(b, set()))
        assert s['others_losing_rows'] == sorted({v for u in removed for v in A[u]} - {c})
        assert s['full'] == (c if force else None)
        (fixed if force else zeros).add(c)
        states.append((rows.copy(), cols.copy(), c, force))
        rows -= removed
        cols.remove(c)
        assert snapshot() == s['after']
        assert s['row_of_same_name_after'] is (c in rows)
        assert s['column_named_as_row_after'] is (r in cols if r is not None else None)

    assert snapshot() == [doc['terminal_rows'], doc['terminal_columns']]
    assert fixed | zeros | cols == vertices
    assert not (fixed & zeros or fixed & cols or zeros & cols)
    # Check an exact disjoint decomposition, including all wraparound edges.
    all_r, all_c, residual, lengths = [], [], set(), []
    for block in doc['blocks']:
        rr, cc = block['rows'], block['columns']
        assert len(rr) == len(cc) >= 2
        all_r.extend(rr)
        all_c.extend(cc)
        lengths.append(len(cc))
        for j, r in enumerate(rr):
            residual.add((r, cc[j]))
            residual.add((r, cc[(j+1) % len(cc)]))
    assert sorted(all_r) == sorted(rows) and sorted(all_c) == sorted(cols)
    assert residual == {(r, c) for r, c in arcs if r in rows and c in cols}
    t = len(fixed)
    q = sum(m % 2 for m in lengths)
    g1 = t + sum((m+1)//2 for m in lengths)
    assert (doc['t'], doc['q'], doc['gamma1']) == (t, q, g1)
    assert doc['equality_for_all'] is (q == 0)
    assert doc['failure_k'] == (2 if q else None)
    assert [entry['k'] for entry in doc['labels']] == sorted({1, 2, doc['k']})

    def values(rs, cs, x, k):
        assert set(x) == cs and all(type(v) is int and 0 <= v <= k for v in x.values())
        totals = {str(r): sum(x[c] for u, c in arcs if u == r and c in cs) for r in rs}
        assert all(v >= k for v in totals.values())
        return totals

    def formatted(x):
        return {str(c): v for c, v in x.items()}

    for sol in doc['labels']:
        k = sol['k']
        assert type(k) is int and k > 0
        vec = sol['vector']
        opt = t*k + sum((m*k + 1)//2 for m in lengths)
        assert opt == k*g1 - q*(k//2) == sol['opt'] == sum(vec)
        assert len(vec) == n and (k != 2 or (opt < 2*g1) == (q > 0))
        assert sol['fixed_cost'] == k*t and sol['lengths'] == lengths
        assert sol['cycle_costs'] == [(m*k+1)//2 for m in lengths]
        x = {c: vec[c] for c in cols}
        for block, amount in zip(doc['blocks'], sol['cycle_costs']):
            assert sum(x[c] for c in block['columns']) == amount
            assert all(x[c] == (k+(j%2 == 0))//2 for j, c in enumerate(block['columns']))
        assert sol['cycle_labels'] == formatted(x)
        sums = values(rows, cols, x, k)
        assert sums == sol['cycle_sums']
        assert len(sol['back']) == len(sol['projected']) == len(states)
        for j in reversed(range(len(states))):
            rs, cs, c, force = states[j]
            bwd = sol['back'][len(states)-1-j]
            fwd = sol['projected'][j]
            cost = k if force else 0
            assert bwd['index'] == j and bwd['restored_column'] == c
            assert bwd['from_sums'] == fwd['new_sums'] == sums
            assert bwd['from_labels'] == fwd['output'] == formatted(x)
            assert bwd['from_cost'] == fwd['new_cost'] == sum(x.values())
            assert c not in x and bwd['d'] == fwd['d'] == cost
            x[c] = cost
            sums = values(rs, cs, x, k)
            assert bwd['to_sums'] == fwd['old_sums'] == sums
            assert bwd['to_labels'] == fwd['input'] == formatted(x)
            assert bwd['to_cost'] == fwd['old_cost'] == sum(x.values())
            assert bwd['from_cost'] + cost == bwd['to_cost']
            target = doc['steps'][j]['receiver']
            assert fwd['receiver_raw'] == (x[target]+x[c] if target is not None else None)
            assert fwd['clipped'] == fwd['slack'] == 0
        assert x == dict(enumerate(vec))
        assert [sums[str(i)] for i in range(n)] == sol['original_sums']
    return t, lengths, q


def main():
    oracle = read_out("baseline.py")
    trace = read_out("first.py")
    assert oracle == (HERE / 'baseline.log').read_bytes()
    assert trace == (HERE / 'trace.json').read_bytes()
    data = json.loads(trace)
    print('baseline.log and trace.json: byte-identical')
    for n in (6, 7, 8):
        graph = dict(n=n, edges=[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]]+[[0,6],[6,7]][:n-6])
        doc = json.loads(read_out("certificate.py", json.dumps(graph).encode()))
        t, lengths, q = validate(graph, doc)
        old = data['graphs'][str(n)]
        assert old['steps'] == doc['steps'] and old['blocks'] == doc['blocks']
        print(f'n={n}, t={t}, m={lengths}, q={q}, all_k={q==0}')
        for sol, case in zip(doc['labels'], old['cases'], strict=True):
            k = sol['k']
            assert k == case['k']
            # Independent histogram by adding edge contributions in both directions.
            hist = Counter()
            for vec in product(range(k+1), repeat=n):
                totals = [0]*n
                for u, v in graph['edges']:
                    totals[u] += vec[v]
                    totals[v] += vec[u]
                if min(totals) >= k:
                    hist[sum(vec)] += 1
            assert [hist[i] for i in range(n*k+1)] == case['oracle']['hist']
            assert min(hist) == sol['opt'] == case['oracle']['opt']
            assert sol['vector'] == case['solution']['vector']
            assert sol['original_sums'] == case['solution']['open_sums']
            assert sol['back'] == case['solution']['back']
            if n == 6 and k == 1:
                pooled = (sum(lengths) * k + 1) // 2
                assert lengths == [3, 3] and pooled == 3 and hist[pooled] == 0
                assert hist[4] == 9 and data['negative']['combined'] == pooled
                assert data['negative']['reached'] and data['negative']['separate'] == 4
                print('  pooled 3 rejected, separate 4 verified')
            print(f"  k={k}, feasible={sum(hist.values())}, minimum={min(hist)}, "
                  f"vector={sol['vector']}, sums={sol['original_sums']}")
    print('OK: six cases only, no external libraries or network')


if __name__ == '__main__':
    main()
