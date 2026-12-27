"""Run the six fixed cases. Print a deterministic, machine-readable certificate."""
import json
from collections import Counter
from baseline import oracle,open_sums
from eliminate import initial,trace,check,forward,solve,cycle_cost,charge

def sample(n,k,T):
    oracle_result,feasible=oracle(n,k)
    steps,rows,cols,blocks=T
    ans=solve(T,k)
    assert ans['opt']==oracle_result['opt']
    x=ans['vector']
    assert len(x)==n and all(type(i)==int and i in range(k+1) for i in x)
    assert min(open_sums(x))>=k and sum(x)==ans['opt']
    ans['open_sums']=open_sums(x)
    counters=[Counter() for s in steps]
    representative={}
    for f in feasible:
        y=dict(enumerate(f))
        assert list(check(*initial(n),y,k).values())==list(open_sums(f))
        events=[]
        for j,s in enumerate(steps):
            y,event=forward(s,y,k)
            events.append(event)
            counters[j][(event['slack'],event['clipped'])]+=1
        check(rows,cols,y,k)
        sums=[sum(y[c] for c in z['columns']) for z in blocks]
        assert all(t>=cost for t,cost in zip(sums,ans['cycle_costs']))
        assert sum(y.values())+ans['fixed_cost']<=sum(f)
        if sum(f)==oracle_result['opt']:
            assert sum(y.values())+ans['fixed_cost']==sum(f)
        for label,select in (('oracle_min',f==oracle_result['argmin']),('full',min(f)==k)):
            if select:
                representative[label]=dict(input=f,steps=events,final_labels=y,final_costs=sums)
    assert len(representative)==2 and all(sum(z.values())==len(feasible) for z in counters)
    summary=[dict(index=j,d=charge(steps[j],k),
                  counts=[dict(slack=a,clipped=b,count=count) for (a,b),count in sorted(z.items())])
             for j,z in enumerate(counters)]
    return dict(n=n,k=k,oracle=oracle_result,solution=ans,forward=representative,forward_all=summary)

def run():
    data={}
    for n in (6,7,8):
        T=trace(n)
        cases=[sample(n,k,T) for k in (1,2)]
        data[n]=dict(initial=initial(n),steps=T[0],rows=T[1],columns=T[2],blocks=T[3],cases=cases)
    # Same trace, k, arithmetic and oracle as the non-mutant. Only pool changes.
    a=data[6]['cases'][0]
    z=a['solution']
    assert (a['n'],a['k'],z['fixed_cost'],z['lengths'])==(6,1,0,[3,3])
    good=cycle_cost(z['lengths'],a['k'])
    bad=cycle_cost(z['lengths'],a['k'],pool=True)
    hist=a['oracle']['hist']
    assert good==a['oracle']['opt']==4 and bad==3 and hist[bad]==0
    assert [v['solution']['opt'] for n in (6,7) for v in data[n]['cases']]==[4,6,4,7]
    return dict(graphs=data,negative=dict(n=6,k=1,blocks=data[6]['blocks'],reached=True,
                separate=good,combined=bad,feasible_at_combined=hist[bad],feasible_at_separate=hist[good]))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    print(json.dumps(run(),ensure_ascii=False,sort_keys=True,indent=2))
