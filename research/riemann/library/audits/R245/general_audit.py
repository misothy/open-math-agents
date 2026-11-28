"""Check arbitrary fixed coordinate subsets against explicit label expansion."""
from audit import code,witness,prodmod
from itertools import product
import random

def main():
    rng=random.Random(2452);comparisons=terms=0
    for n in (1,2,3,4):
        ell=(n-1).bit_length();m=n*ell
        for q in (2,3,5,6,7):
            for _ in range(20):
                X=[[rng.randrange(q) for _ in range(n)] for _ in range(n)]
                fixed={j:rng.randrange(q) for j in range(m) if rng.randrange(2)}
                free=[j for j in range(m) if j not in fixed]
                def mixed(t):
                    y=dict(fixed);y.update(zip(free,t));return tuple(y[j] for j in range(m))
                direct=sum(witness(X,mixed(t),q) for t in product((0,1),repeat=len(free)))%q
                z=0
                for f in product(range(n),repeat=n):
                    Xf=[[X[i][j] if j==f[i] else 0 for j in range(n)] for i in range(n)]
                    word=sum((code(j,ell) for j in f),())
                    z+=witness(Xf,mixed(tuple(word[j] for j in free)),q)
                    terms+=1
                assert z%q==direct,(n,q,X,fixed,z,direct)
                comparisons+=1
    # Recover all coefficients of a randomly chosen row-homogeneous polynomial
    # from actual monomial evaluation on its one-hot matrices.
    coeff_checks=0
    for n in (1,2,3,4):
        fs=list(product(range(n),repeat=n))
        for q in (2,3,5,6,7):
            c={f:rng.randrange(q) for f in fs}
            for g in fs:
                val=sum(c[f]*prodmod((int(f[i]==g[i]) for i in range(n)),q) for f in fs)%q
                assert val==c[g]
                coeff_checks+=1
    print(dict(arbitrary_prefix_comparisons=comparisons,row_choice_terms=terms,coefficient_recovery_checks=coeff_checks))
if __name__=='__main__':main()
