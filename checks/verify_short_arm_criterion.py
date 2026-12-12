from itertools import product
from itertools import combinations

def is_tree(n, edges):
    parent = list(range(n))
    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a
    for a, b in edges:
        a, b = find(a), find(b)
        if a == b:
            return False
        parent[a] = b
    return True  # n-1 acyclic edges


def joint(n,edges):
    for x,y in combinations(range(n+2),2):
        slots=[s for s in range(n+2) if s not in (x,y)]
        used={abs(slots[a]-slots[b]) for a,b in edges}
        if len(used)!=n-1 or y-x in used:continue
        missing,=set(range(1,n+2))-used-{y-x}
        for middle,tip in ((x,y),(y,x)):
            for site in (middle-missing,middle+missing):
                if site in slots:yield slots.index(site),middle,tip


def predict(n,edges):
    answer=set()
    for h in range(n):
        degree=sum(h in e for e in edges)
        inside=sum((a<h and b<h) or (a>h and b>h) for a,b in edges)
        B=2*inside+degree+1
        word=[1 if h in (a,b) else 2 if a<h<b else 0 for a,b in edges]
        if not word or word[0]!=0:continue
        index=1
        while index<B-2:
            if word[index:index+1]==[1]:
                index+=1
            elif word[index:index+2]==[2,0]:
                index+=2
            else:break
        if index!=B-2 or any(x!=2 for x in word[index:]):continue
        for r in (h-B,h-B+2,h+B-2,h+B):
            if 0<=r<n:answer.add(r)
    return answer

total=0
for n in range(3,9):
    for E in product(*[[(a,a+d) for a in range(n-d)] for d in range(1,n)]):
        if not is_tree(n,E):continue
        expected={r for r,x,y in joint(n,E) if abs(x-y)==2}
        assert predict(n,E)==expected,(n,E,predict(n,E),expected)
        total+=1
print("Direct verification of short-arm word and bridge criterion on",total,"graceful orders.")
