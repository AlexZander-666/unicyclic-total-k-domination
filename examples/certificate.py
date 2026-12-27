"""Construct a structural certificate for one connected simple unicyclic graph.

Input on stdin is JSON {"n": n, "edges": [[u,v], ...], "k": positive_integer}.
Vertices are 0 .. n-1. Each edge occurs once, in either direction. k is optional.
The graph-only pass runs once. Cases 1 and 2 are always emitted.
"""
import json
import sys
from eliminate import check, forward, solve, step, terminal, transpose


def original(n, edges):
    if type(n) is not int or n < 3 or type(edges) is not list or len(edges) != n:
        raise ValueError("Expected n >= 3 and precisely n edges")
    adjacency = {v: set() for v in range(n)}
    for e in edges:
        if not isinstance(e, (list, tuple)) or len(e) != 2:
            raise ValueError("An edge must be an endpoint pair")
        u, v = e
        if any(type(i) is not int or not 0 <= i < n for i in (u, v)):
            raise ValueError("Invalid vertex")
        if u == v or v in adjacency[u]:
            raise ValueError("Loop or duplicate edge")
        adjacency[u].add(v)
        adjacency[v].add(u)
    # A spanning tree then leaves exactly one edge outside it.
    todo = [0]
    seen = {0}
    while todo:
        u = todo.pop()
        for v in adjacency[u] - seen:
            seen.add(v)
            todo.append(v)
    if len(seen) != n:
        raise ValueError("Disconnected graph")
    return {v: sorted(neighbors) for v, neighbors in adjacency.items()}, list(range(n))


def decompose(n, edges):
    """Explicit snapshots, favoring easy verification over minimum storage."""
    rows, cols = original(n, edges)
    history = []
    while True:
        option = step(rows, cols)
        if option is None:
            return history, rows, cols, terminal(rows, cols)
        mode, r, c, b = option
        rev = transpose(rows, cols)
        full = c if mode in ('single', 'forced') else None
        removed = rev[c] if full is not None else []
        next_rows = {s: [j for j in v if j != c]
                     for s, v in rows.items() if s not in removed}
        next_cols = [j for j in cols if j != c]
        history.append(dict(
            mode=mode, row=r, column=c, receiver=b, full=full,
            before=[rows, cols], after=[next_rows, next_cols],
            removed_rows=removed, touched_rows=sorted(set(rev[c] + rev.get(b, []))),
            others_losing_rows=sorted({j for s in removed for j in rows[s] if j != c}),
            row_of_same_name_after=c in next_rows,
            column_named_as_row_after=r in next_cols if r is not None else None,
        ))
        rows, cols = next_rows, next_cols


def certificate(n, edges, k=2):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if type(k) is not int or k < 1:
        raise ValueError("Expected a positive integer k")
    traj = decompose(n, edges)
    steps, rows, cols, blocks = traj
    sizes = [len(block["columns"]) for block in blocks]
    t = sum(s["full"] is not None for s in steps)
    q = sum(m % 2 for m in sizes)
    gamma1 = t + sum((m + 1) // 2 for m in sizes)
    assert len(steps) + sum(sizes) == n and q <= 2
    labels = []
    for d in sorted({1, 2, k}):
        sol = solve(traj, d)
        costs = d * t + sum((m * d + 1) // 2 for m in sizes)
        assert costs == sol["opt"] == gamma1 * d - q * (d // 2)
        x = dict(enumerate(sol["vector"]))
        sums = check(*original(n, edges), x, d)
        projected = []
        for s in steps:
            x, event = forward(s, x, d)
            projected.append(event)
        assert x == sol["cycle_labels"]
        labels.append(dict(k=d, original_sums=list(sums.values()),
                           projected=projected, **sol))
    return dict(n=n, edges=edges, k=k, steps=steps, terminal_rows=rows,
                terminal_columns=cols, blocks=blocks, t=t, q=q,
                gamma1=gamma1, equality_for_all=(q == 0),
                failure_k=2 if q else None, labels=labels)


def main():
    instance = json.load(sys.stdin)
    if not isinstance(instance, dict) or set(instance) not in ({"n", "edges"}, {"n", "edges", "k"}):
        raise ValueError("Expected n, edges and optional k")
    json.dump(certificate(**instance), sys.stdout, ensure_ascii=False, separators=(",", ":"))
    print()


if __name__ == "__main__":
    main()
