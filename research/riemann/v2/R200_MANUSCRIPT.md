# Exact sum-check transcripts for a sparse-row permanent witness
## Consolidated technical manuscript — Project Riemann 2.0

Misothy, AI-assisted by ChatGPT (GPT-6.2), 2026-12-02. Based on R200, R245, R307–312, R316–318 and R349–351. Written proof and reproduced computational tests; not an independently reviewed preprint, kernel-certified full theorem, official submission or scientific priority claim. No new R number is assigned for consolidation.

### 1. Statement

Let A be an n by n matrix over a commutative unital ring R, n>=2, with fixed structural row supports S_i subset [0,n). A_ij=0 outside S_i; listed weights may themselves vanish. Put m=sum_i |S_i|, k=#rows with |S_i|>2, ell=ceil(log2 n). Empty rows yield the zero witness. For a Boolean label j let L_j(y) be the product of the ell literals selecting its binary code. Define

    H_i(y)=sum_{j in S_i} A_ij L_j(y)
    D(x,y)=1-product_t(1-x_t-y_t+2*x_t*y_t)
    P_A(Y)=product_{a<b} D(Y_a,Y_b) product_i H_i(Y_i).

This is exactly the original R200 polynomial (archive/R196-R200-original.md, blob 3b10dd16843bd23af27ef44346a5d936a805f1a5), not the multilinear representative of the same Boolean function.

Theorem. (i) The Boolean sum of P_A equals per(A), and every witness variable has degree at most n. (ii) Exact formal sum-check messages for arbitrary fixed histories and witness order reduce to a sum of rectangular injections on untouched rows, over R[z]. For a cut with product T of the numbers of distinct supported tails of touched rows, the direct construction uses T injection evaluations. (iii) For a finite field F_q with q>n and row-major most-significant-bit-first order, all honest round polynomials can be emitted in

    O(n B T_sum+n^3 ell) field operations,
    B=O(n ell+m+n(k+1)2^k),
    T_sum=sum_i sum_{a=0}^{ell-1} |{j mod 2^a:j in S_i}|.

For fixed k this is O(n^3 ell^2). The explicit verifier uses O((n^2+m)ell) field operations, O(n^2 ell) communicated field elements and n ell rounds. Its completeness is perfect; uniform independent challenges give false-claim acceptance at most 1-(1-n/q)^(n ell), hence at most n^2 ell/q. These are unit-cost field-operation bounds, not bit complexity or a measured speedup. No F1/F2 hardness hypothesis is needed.

### 2. Boolean identity and off-cube distinction

On Boolean blocks L_j is the indicator of the code j. Invalid codes zero H_i; for valid codes D is zero precisely at repeated labels and one at different labels. Thus nonzero terms are weighted permutations and summing yields the permanent. Each coordinate occurs in at most one linear factor H_i and n-1 pair factors, individually linear in that coordinate, proving the degree cap. Since xy+(1-x)(1-y)=1-x-y+2xy, R317 is formally identical to original R200 in every commutative ring.

For a Boolean block encoding j, D(x,bin(j))=1-L_j(x) identically even if x is non-Boolean: each bit factor of equality is the corresponding literal. In particular challenged rows cannot be treated as choosing a unique column. Replacing P_A by its multilinearization generally changes exact messages: for the 2-by-2 identity matrix the first original message is (1-z)^2 rather than 1-z.

### 3. Rectangular weighted injection lemma

For r<=n supported rows let J(B)=sum over injective maps pi:[r]->[n] of product_i B_i,pi(i). A row with empty support makes J zero. Let k' be the number of rows supported on more than two columns, and m' the total support size. Ordinary two-entry rows are edges between their two column vertices, singleton rows loops; parallel edges are retained, and isolated columns included. For a connected component with v vertices and e ordinary edges:
* e>v makes the entire injection sum zero by pigeonhole.
* e=v gives a unicyclic component with all vertices occupied. Peel ordinary leaf edges, forcing their assignments to their leaves. The remaining loop has a single assignment; a cycle of length >=2, including parallel edges, has two orientations. Sum their products and multiply the peeled factors, calling the result Z_C.
* e=v-1 is a tree, leaving exactly one root u unoccupied. Every edge must be assigned away from u (peel leaves other than u). Let W_C(u) be that unique weight product. Rerooting computes all W_C in linear arithmetic work: root once; multiply descendant factors bottom-up; pass outside products top-down with sibling prefix/suffix products. This uses no inverses. An isolated column has W=1.

There are no other connected cases. For each tree set b_C=sum_u W_C(u), B_iC=sum_{u in C intersect S_i} B_iu W_C(u) for each exceptional row i. A tree is either left unmatched by exceptional rows, contributing b_C, or occupied by exactly one exceptional row, contributing B_iC; unicycles have no free column. Starting dp(empty)=1 and dp(other)=0, processing each tree updates

    dp_new(S)=b_C dp(S)+sum_{i in S} B_iC dp(S minus {i}).

The product of all Z_C times dp(all exceptional rows) is J. This is a bijective weighted partition by ordinary orientations and chosen exceptional rows. If there are fewer trees than exceptional rows, return zero. Computing sparse B_iC by accumulating the listed exceptional edges, then processing all T trees, costs O(n+m'+T(k'+1)2^k') ring operations. Use rolling DP arrays and sparse weight lists. This holds over polynomial rings, including zero divisors and characteristic two. In the square feasible case T=k'; no tree may be left unused. The Python reference uses a denser weight-accumulation loop than this theoretical implementation.

### 4. Exact arbitrary-order residual identity

At a given round put the trial coordinate equal to z and every previously challenged coordinate equal to its actual scalar. Let F be touched rows and U untouched rows. For each touched row a, let V_a be its remaining Boolean coordinates and let A_a={bin(j)|V_a:j in S_a}, as a set of distinct words. Outside this pool H_a vanishes; if V_a is empty the pool has one empty word provided support is nonempty. Enumerate the Cartesian product of these pools. Each choice completes the touched blocks y_a, with z in exactly one. Set

    C=product_{a in F} H_a(y_a) product_{a<b in F} D(y_a,y_b)
    W_j=product_{a in F}(1-L_j(y_a))
    B_bj=A_bj W_j  for b in U.

For fixed choice, summing over untouched Boolean blocks reduces to J(B), because their selectors remove invalid labels and their mutual pair factors remove collisions; every mixed pair contributes exactly W_j. Therefore the next formal message is sum_choice C J(B). Each choice is disjoint and every potentially nonzero assignment is included exactly once. This is a polynomial identity, not agreement at sample points. It applies to arbitrary adaptive scalar histories and rings. If b ordinary and c exceptional rows are partially assigned at this cut, T<=2^b n^c; an FPT claim in k alone is NOT made for unrestricted interleavings. Direct polynomial-ring computation is FPT in k+max ceil(log2 T).

### 5. Cached row-major transcript

For completed rows a<i cache

    C_i=product_{a<i} H_a(x_a) product_{a<b<i} D(x_a,x_b)
    W_ij=product_{a<i}(1-L_j(x_a)).

Start with all ones. At current row y, sum only distinct supported tails, evaluate H_i(y), D(x_a,y) for a<i, the modified column weights W_ij(1-L_j(y)), and J on future rows. Multiply by C_i. This is section 4 with one current row, so gives the exact message. On completion update C and W by multiplying the respective new factors. No division by a matrix weight or cache entry occurs. Factor preparation and rectangular contraction cost B per scalar trial value and tail. The total completed-row cache work is O(n^2 ell+m ell).

A round leaving a Boolean bits has exactly |{j mod 2^a:j in S_i}| distinct tails; hence

    T_i<=sum_{a=0}^{ell-1} min(|S_i|,2^a)<=min(|S_i|ell,2^ell-1).

The first bound is sharp for each size s by S_i={0,...,s-1}. Thus T_sum<=2(n-k)ell+2nk. Choose n+1 distinct field elements; these need not be integer embeddings (important when char(F_q)<=n). Evaluate the exact residual at these points and interpolate the degree <=n polynomial. Precompute all Lagrange basis coefficient vectors in O(n^3) field operations by schoolbook products of linear factors; one linear combination costs O(n^2) per round. Total O(n B T_sum+n^3 ell) includes initial permanent via section 3 and cache updates. For fixed k, m=O(n), T_sum=O(n ell), B=O(n ell), proving the advertised bound.

### 6. Verifier

Verify the formal degree cap and consistency M(0)+M(1)=previous claim, then sample uniform independent challenge and update. Check final evaluation directly using P_A. There are n ell rounds; messages contain at most n+1 coefficients; final factor evaluation costs O((n^2+m)ell). If the running claim is wrong, a consistent message must differ from the honest message. A nonzero univariate polynomial of degree <=n has at most n roots in a field. At every such round, conditional on not having repaired the false claim yet, repair probability is <=n/q. At final evaluation an unrepaired wrong claim is rejected. This proves the product survival bound and union bound; no claim of this soundness over arbitrary rings. Perfect completeness follows by telescoping exact messages. This is classical sum-check, not a new soundness result.

### 7. Prior art and exact novelty boundary

The original permanent computation problem in this parameter range is not newly tractable. Cifuentes and Parrilo, An efficient tree decomposition method for permanents and mixed discriminants, LAA 2016, DOI 10.1016/j.laa.2015.12.004, give bounded-treewidth permanent algorithms. In our feasible ordinary-row graph, each component is a tree or unicycle; subdividing edges by ordinary row nodes (and representing singleton loops as leaves) gives a bipartite graph of treewidth <=2. Putting all k exceptional row nodes in each bag gives width <=k+2, so general bounded-width matching DP already provides a route to FPT weighted row-saturating matchings. The explicit component formula above is not a claim that FPT itself is new. See also Kogan's earlier sparse permanent complexity results, discussed in On the fixed parameter complexity of graph enumeration problems definable in monadic second-order logic (Discrete Applied Mathematics, 2001), and the classical subset DP.

Classical sum-check: Lund, Fortnow, Karloff and Nisan, Algebraic Methods for Interactive Proof Systems, JACM 39(4), 1992, DOI 10.1145/146585.146605. Modern sum-check implementations optimize multilinear/product evaluation (e.g. Dao et al., The Sum-Check Protocol over the Monomial Basis, and Other Optimizations, ePrint 2026/762; Time-Space Trade-Offs for Sumcheck, ePrint 2025/1473). They are relevant comparators, not evidence that our exact integration is unprecedented. The defensible candidate is the direct residual identity for this particular nonmultilinear factored witness, with explicit structural-tail and cached-transcript bounds. Full literature comparison remains outstanding. For fixed k the verifier could also compute the permanent directly by section 3; the protocol's verifier is independent of k, not an asserted advantage for every sparse instance. No P vs NP result, cryptographic succinctness, unconditional lower bound or first-solve claim.

### 8. Reproduction and formal acceptance gates

R316–318 and R349–351 audits reproduced byte-for-byte in the current batch using their original published sources. The newly executed extension-field audit addresses a previously explicit coverage gap. It implements finite-field arithmetic by polynomial reduction, validates associativity and distributivity on 40,709 ordered triples and all nonzero inverses, and rejects a reducible modulus. It compares all actual cached messages against noninterpolated symbolic messages and, for n<=4, against an independent explicit original-expression Boolean suffix oracle. Across GF(4), GF(8), GF(9), GF(16), GF(25), GF(27): 72 transcripts, 578 symbolic comparisons, 248 independent original comparisons, 3,936 Boolean suffix terms, 9,202 evaluations at all field elements, 1,625 interpolation basis checks, 536 non-prime-subfield challenges, 416 nonlinear messages, 255 completed-row cache checks. Two executions byte-identical. Exact field-element encodings are not confused with integer embeddings. This is a finite audit, not a full Lean proof or an optimized-runtime benchmark.

From repository root:
    python3 research/riemann/v2/audits/r200_extension_field_audit.py research/riemann/library/audits/R316_R318/audit.py

Formal gate inventory:
- Historical R245.lean (blob 61b69a0e0e41359ffd11bb6176b662169d7ec8f2): witness_permanent, formal_permanent, general_suffix and related actual ring semantics previously checked, 17 reports already counted. Do not double count.
- Outstanding A: mixed scalar/Boolean equality identity and exact arbitrary-cut residual identity in the same R245 witness definitions, including arbitrary supported tails and rectangle injection sum. This is first formal target.
- Outstanding B: graph pseudoforest component bijections, weighted reroot and subset DP correctness; require finite graph/matching definitions and precise occurrence semantics for parallel edges.
- Outstanding C: cache update invariants and exact interpolation transcript correctness. Formal degree bounds separately. Unit-cost complexity requires an explicit algorithm/cost model, not just equational correctness.
- Outstanding D: finite-field verifier probability theorem, linking to exact messages; use prior formal sum-check foundation where compatible.
- Outstanding E: independent literature review and independent reproduction. No external acceptance recorded.

No further routine theorem expansion until these gates advance. A mathematically consolidated manuscript now exists; full formalization and independent scientific review do not.
