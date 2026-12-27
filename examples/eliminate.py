"""Structural elimination. The trace builder never sees k or label values."""
def initial(n):
    edges=[(i,(i+1)%6) for i in range(6)]+[(0,6),(6,7)][:n-6]
    adj={i:set() for i in range(n)}
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return {r:sorted(v) for r,v in adj.items()},list(range(n))

def transpose(rows,cols):
    return {c:[r for r,v in rows.items() if c in v] for c in cols}

def step(rows,cols):
    rev=transpose(rows,cols)
    for r,v in rows.items():
        if len(v)==0:
            raise ValueError(('isolated demand',r))
    for c,v in rev.items():
        if not v:
            return 'idle',None,c,None
    for r,v in rows.items():
        if len(v)==1 and len(rev[v[0]])==1:
            return 'single',r,v[0],None
    for r,v in rows.items():
        if len(v)==1:
            return 'forced',r,v[0],None
    for c,v in rev.items():
        if len(v)==1:
            r=v[0]
            return 'transfer',r,c,min(t for t in rows[r] if t!=c)
    return None

def terminal(rows,cols):
    rev=transpose(rows,cols)
    assert all(len(v)==2 for v in [*rows.values(),*rev.values()])
    seen=set()
    used=set()
    blocks=[]
    for start in cols:
        if start in seen:
            continue
        c=start
        cc=[]
        rr=[]
        while True:
            assert c not in seen
            cc.append(c)
            seen.add(c)
            r=min(t for t in rev[c] if t not in used)
            rr.append(r)
            used.add(r)
            c,=[t for t in rows[r] if t!=c]
            if c==start:
                break
        assert len(cc)>=2
        blocks.append(dict(columns=cc,rows=rr))
    assert used==set(rows) and seen==set(cols)
    return blocks

def trace(n):
    rows,cols=initial(n)
    steps=[]
    while True:
        rule=step(rows,cols)
        if rule is None:
            return steps,rows,cols,terminal(rows,cols)
        mode,r,c,b=rule
        rev=transpose(rows,cols)
        force=mode in ('forced','single')
        removed=rev[c] if force else []
        touched=sorted(set(rev[c]+rev.get(b,[])))
        newrows={s:[i for i in v if i!=c] for s,v in rows.items() if s not in removed}
        newcols=[i for i in cols if i!=c]
        steps.append(dict(mode=mode,row=r,column=c,receiver=b,full=c if force else None,
                          before=[rows,cols],after=[newrows,newcols],removed_rows=removed,
                          touched_rows=touched,others_losing_rows=sorted({j for s in removed
                          for j in rows[s] if j!=c}),row_of_same_name_after=c in newrows,
                          column_named_as_row_after=r in newcols if r is not None else None))
        rows,cols=newrows,newcols

def charge(s,k):
    return k if s['full'] is not None else 0

def check(rows,cols,x,k):
    assert sorted(x)==cols and all(0<=v<=k and isinstance(v,int) for v in x.values())
    sums={r:sum(x[c] for c in v) for r,v in rows.items()}
    assert all(v>=k for v in sums.values())
    return sums

def forward(s,x,k):
    before=check(*s['before'],x,k)
    y=x.copy()
    c,b=s['column'],s['receiver']
    moved=y.pop(c)
    if s['full'] is not None:
        assert moved==k
    total=None
    if b is not None:
        total=y[b]+moved
        y[b]=min(k,total)
    after=check(*s['after'],y,k)
    d=charge(s,k)
    slack=sum(x.values())-sum(y.values())-d
    assert slack>=0
    return y,dict(input=x,output=y,old_cost=sum(x.values()),new_cost=sum(y.values()),
                  d=d,slack=slack,receiver_raw=total,clipped=max(0,total-k) if total is not None else 0,
                  old_sums=before,new_sums=after)

def recover(s,y,k):
    reduced=check(*s['after'],y,k)
    x=y.copy()
    c=s['column']
    assert c not in x
    x[c]=charge(s,k)
    original=check(*s['before'],x,k)
    assert sum(x.values())==sum(y.values())+charge(s,k)
    return x,dict(from_labels=y,to_labels=x,from_sums=reduced,to_sums=original,
                  from_cost=sum(y.values()),to_cost=sum(x.values()),d=charge(s,k),restored_column=c)

def cycle_cost(lengths,k,pool=False):
    if pool: # Deliberate mutant: change just the position of the ceiling.
        return (sum(lengths)*k+1)//2
    return sum((m*k+1)//2 for m in lengths)

def solve(T,k):
    steps,rows,cols,cycles=T
    y={}
    costs=[]
    for block in cycles:
        cc=block['columns']
        assert set(cc).isdisjoint(y)
        for j,c in enumerate(cc):
            y[c]=(k+1)//2 if j%2==0 else k//2
        costs.append(sum(y[c] for c in cc))
    sums=check(rows,cols,y,k)
    lengths=[len(b['columns']) for b in cycles]
    assert costs==[(m*k+1)//2 for m in lengths]
    assert sum(costs)==cycle_cost(lengths,k)
    ans=dict(cycle_labels=y,cycle_sums=sums,lengths=lengths,cycle_costs=costs,
             fixed_cost=sum(charge(s,k) for s in steps),back=[])
    for j in reversed(range(len(steps))):
        y,detail=recover(steps[j],y,k)
        ans['back'].append(dict(index=j,**detail))
    ans['vector']=[y[i] for i in range(len(y))]
    ans['opt']=sum(y.values())
    assert ans['opt']==ans['fixed_cost']+sum(costs)
    return ans
