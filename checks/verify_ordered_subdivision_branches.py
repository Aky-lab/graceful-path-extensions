from collections import Counter
from random import Random
from verify_path_chain_indices import path_order


def build(parent,side,width):
    # Packet zero, the first right branch, contains the abstract root itself.
    sides=[[i for i in range(len(parent)) if side[i]==x] for x in (0,1)]
    order=sides[0][::-1]+sides[1]
    prefix={};total=0
    for i in order:prefix[i]=total;total+=width[i]
    positions=[];ends=[];colors=[];links=[];local_min=0
    for i,p in enumerate(parent):
        ancestors=set();j=p
        while j>=0:ancestors.add(j);j=parent[j]
        t=sum(width[j] for j in range(i) if side[j]==side[i] and j not in ancestors)
        if side[i] and i and 0 not in ancestors:t-=1
        assert 0<=t<width[i]
        enter=t if side[i] else width[i]-1-t
        seq=path_order(2*width[i],enter)
        assert seq is not None
        base=len(positions)
        if i:
            earlier=ends[p] if p>=0 else 0
            first=1-colors[earlier]
            links.append((earlier,base))
        else:first=0
        for j,x in enumerate(seq):
            colors.append(first^(j%2));positions.append(prefix[i]+x)
            if j:links.append((base+j-1,base+j))
        ends.append(len(positions)-1)
    ranks=[x if not c else 2*total-1-x for x,c in zip(positions,colors)]
    assert sorted(ranks)==list(range(2*total))
    assert sorted(abs(ranks[x]-ranks[y]) for x,y in links)==list(range(1,2*total))
    assert all(colors[x]!=colors[y] for x,y in links)
    return max(Counter(parent).values()),len(ranks)


if __name__=='__main__':
    rng=Random(813);cases=largest=degree=0
    for trial in range(1800):
        parent=[-1];side=[1];width=[rng.randrange(1,5)]
        for i in range(1,rng.randrange(2,17)):
            p=rng.randrange(-1,i);s=rng.randrange(2) if p==-1 else side[p]
            ancestors=set();j=p
            while j>=0:ancestors.add(j);j=parent[j]
            lower=1+sum(width[j] for j in range(i) if side[j]==s and j not in ancestors)
            if lower>6:break
            width.append(rng.randrange(lower,7));parent.append(p);side.append(s)
        a,n=build(parent,side,width)
        degree=max(degree,a);largest=max(largest,n);cases+=1
    print(cases,'balanced alpha layouts, largest order',largest,'maximum tested number of branches at a parent',degree)
