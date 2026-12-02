"""Exact residue sampler and bounded-error strategy-verifier gap checks."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import comb

def main():
    samplers=path_cases=gap_checks=0
    for q in range(2,65):
        for b in range(1,13):
            N=1<<b;a,r=divmod(N,q)
            count=Counter(x%q for x in range(N))
            tv=sum(abs(Q(count[x],N)-Q(1,q)) for x in range(q))/2
            assert tv==Q(r*(q-r),N*q)<=Q(q,4*N)
            samplers+=1
    for q in (2,3,5,7,9):
        for b in range(1,6):
            N=1<<b;count=Counter(x%q for x in range(N))
            tv=sum(abs(Q(count[x],N)-Q(1,q)) for x in range(q))/2
            for m in range(1,4):
                total=0
                for h in product(range(q),repeat=m):
                    p=Q(1)
                    for x in h:p*=Q(count[x],N)
                    total+=abs(p-Q(1,q**m))
                assert total/2<=m*tv
                path_cases+=1
    # Sample N >= 3*m*q, additive error <= 1/12.
    # True acceptance 2/3 -> >= 7/12; false <= 1/3 -> <= 5/12.
    # 201 repetitions already suffice, by exact binomial tails.
    t=201
    def majority(p):
        return sum(comb(t,i)*p**i*(1-p)**(t-i) for i in range(t//2+1,t+1))
    assert majority(Q(7,12))>Q(2,3) and majority(Q(5,12))<Q(1,3)
    for q in (3,9,27,81,243):
        for m in range(1,101):
            N=1<<(3*m*q-1).bit_length();r=N%q
            assert Q(m*r*(q-r),N*q)<=Q(1,12)
            gap_checks+=1
    print(dict(sampler_cases=samplers,product_distribution_cases=path_cases,field_round_gap_checks=gap_checks,majority_repetitions=t,negative_control='passed'))
if __name__=='__main__':main()
