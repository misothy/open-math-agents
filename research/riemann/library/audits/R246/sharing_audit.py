"""Targeted shared-product family: every subset arrives at the same product."""
from audit import support, evaluate, compile, domains
from itertools import product
import json
from pathlib import Path

def family(k):
    G=[('var',i,1) for i in range(k)]+[('const',1)]
    def sum_nodes(ids):
        if not ids:return k
        z=ids[0]
        for i in ids[1:]:G.append(('add',z,i));z=len(G)-1
        return z
    s=sum_nodes(list(range(k)));G.append(('mul',s,s));g=len(G)-1
    terms=[]
    for mask in range(1<<k):
        t=sum_nodes([i for i in range(k) if mask>>i&1]);G.append(('mul',g,t));terms.append(len(G)-1)
    sum_nodes(terms)
    return G,g

def run():
    rows=[];checks=0
    for k in range(1,8):
        G,g=family(k);S,T,h,old,P,L,A,D,C=domains(G,1)
        H,z,cache,calls,p,l,t,a=compile(G,k,1,3,True)
        J,y,oc,ocalls,_,_,oldt,olda=compile(G,k,1,3,False)
        assert len(D[g])==2**k and len(C[g])==2**k
        assert sum(2**len(B) for B in C[g])==3**k
        target_old=sum(2**k*(k-len(B)+2) for B in D[g]);target_new=2**k+3*(3**k-2**k)
        assert 2*target_old==(k+4)*4**k
        assert sum(1 for (i,c) in cache if i==g)==3**k
        assert len(H)==2*k+3+A+P+3*L and len(J)==2*k+3+old
        assert len(H)<=len(J)
        for x in product((0,1),repeat=k):
            v=evaluate(G,x,3)[-1];assert evaluate(H,x,3)[z]==evaluate(J,x,3)[y]==v;checks+=1
        # Input product's two operands share all k blocks; it is not syntactically disjoint.
        V=support(G);_,u,v=G[g];assert V[u]&V[v]==set(range(k))
        rows.append(dict(k=k,input_vertices=len(G),old_product_vertices=target_old,new_product_vertices=target_new,old_total=len(J),new_total=len(H)))
    result=dict(cases=len(rows),assignment_checks=checks,examples=rows)
    print(json.dumps(result,indent=2));Path(__file__).with_name('sharing_results.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':run()
