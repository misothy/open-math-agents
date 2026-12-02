"""Exhaustive Gray-grid coverage, adjacency and reverse-traversal test."""
from itertools import product
from audit import gray

def main():
    n=t=0
    for b in range(1,9):
        for k in range(6):
            L=list(gray(b,k))
            assert len(L)==len(set(L))==b**k
            assert set(L)==set(product(range(b),repeat=k))
            assert all(sum(abs(x-y) for x,y in zip(a,z))==1 for a,z in zip(L,L[1:]))
            assert list(gray(b,k,True))==L[::-1]
            n+=1;t+=len(L)
    print(dict(parameter_cases=n,tuples=t,reverse_traversal='passed'))
if __name__=='__main__':main()
