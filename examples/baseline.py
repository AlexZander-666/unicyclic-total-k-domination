"""Independent exhaustive oracle on exactly the three specified labelled graphs."""
from itertools import product

def open_sums(x):
    # Hand-coded sums for each original vertex, no residual representation.
    a,b,c,d,e,f,*tail=x
    if len(tail)==0:
        return f+b, a+c, b+d, c+e, d+f, e+a
    if len(tail)==1:
        return f+b+tail[0], a+c, b+d, c+e, d+f, e+a, a
    g,h=tail
    return f+b+g, a+c, b+d, c+e, d+f, e+a, a+h, g

def oracle(n,k):
    assert n in (6,7,8) and k in (1,2)
    feasible=[]
    hist=[0]*(n*k+1)
    seen=0
    for x in product(range(k+1),repeat=n):
        seen+=1
        if min(open_sums(x))>=k:
            feasible.append(x)
            hist[sum(x)]+=1
    assert seen==(k+1)**n
    best=min(i for i,p in enumerate(hist) if p)
    return dict(labels=seen,feasible=len(feasible),hist=hist,opt=best,
                argmin=next(x for x in feasible if sum(x)==best)),feasible

if __name__=='__main__':
    for n in (6,7,8):
        for k in (1,2):
            print(n,k,oracle(n,k)[0])
