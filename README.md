# Open sets of periodic orbits in smooth Minkowski billiards

[![Lean 4 Verified](https://img.shields.io/badge/Lean%204-7%2F7%20Theorems%20%7C%204%2F4%20Checks%20%7C%20Nanoda%2075%2C752%20decls-brightgreen)](lean/VERIFICATION_SUMMARY.md)

> **Formal Verification in Lean 4 (v3.1.0):** All headline results (Theorems 1–5 and Corollary 1, plus the earlier `main_theorems` bundle) are formally proved in [`lean/`](lean/) (509 production modules, 11,791 declarations, 8,856 theorems; `0 sorry`, `0 axiom`, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) and independently checked by `lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, and stock Rust `nanoda_bin` (75,752 exported declarations, 0 errors). The 136 MB full kernel export archive `minkowski_billiard_v310_export.ndjson.gz` is attached to the GitHub `v3.1.0` Release.


[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
**v3.0.0** · December 16, 2026 · [Citation metadata](CITATION.cff)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Run all checks](verify/verify.sh) · [Recorded output](verify/VERIFIED.log)

## Open periodic families on convex tables

In every dimension $d\ge 2$, there are smooth reversible strongly convex norms approaching the Euclidean norm in $C^\infty(S^{d-1})$ for which a billiard map on a smooth bounded convex table has an iterate equal to the identity on a nonempty open set. The tables and periods vary. The planar tables are simply connected.

Each family is open in the full $2(d-1)$-dimensional outgoing section and gives a positive-measure set of periodic interior states. Each flight ends at its first boundary hit, which is transverse. The open segment lies inside the table, where other flights may cross it. The examples use flat contacts.

| Result | Construction |
| --- | --- |
| Theorem 1 | Smooth approximation on convex tables for every $d\ge 2$. Repeated visits use the same momentum patches and supporting planes. |
| Theorem 2(i) | In the plane, least period nine and Minkowski perimeter nine. One branch has canonical area $>9/5000$ and normalized area $>1/12000$. The nine disjoint branches together have normalized area $>1/1300$. |
| Theorem 2(ii) | Planar examples with least periods $4n+1$, $n\ge2$, and convergence in $C^2(S^1)$. |
| Theorem 2(iii) | For $d\ge 3$, least period at most $2(d-1)(4d+3)$. Section 6.3 gives a 44-flight example over $\mathbb{Q}(\sqrt{2})$ in dimension three. |

The area fractions concern the single nonagon example. They use the canonical area of the whole outgoing section as denominator. The smooth approximation theorem gives no uniform lower bound for the size of its families.

## Rigidity

**Theorem 3.** On every smooth convex table, the regular three-periodic states lie in a countable union of smooth hypersurfaces and have collision measure zero under the norm hypotheses below. The $C^4$ and $C^3$ conditions measure closeness within the class of smooth reversible strongly convex norms. The order is the least positive order of a nonzero derivative of $B^3-\mathrm{id}$ at a triangular orbit.

| Dimension | Norm sufficiently close to Euclidean in | Sharp upper bound on the order |
| --- | --- | --- |
| $d=2$ | $C^4(S^1)$ | 3 |
| $d\ge3$ | $C^3(S^{d-1})$ | 2 |

The neighborhoods are independent of the table. Both orders are attained on tables of everywhere positive curvature. For the Euclidean norm itself, Sections 11.2, 12 and 13.1 prove the sharp upper bound two in every dimension. **Corollary 1** transfers the dimension-dependent bounds of Theorem 3 to arbitrary smooth reversible strongly convex norms when the table is centrally symmetric, positively curved and its support function is sufficiently close to one in the indicated topology after centering and a linear change of coordinates.

**Theorem 4.** Suppose the table has everywhere positive second fundamental form. No open periodic family of any period can have its initial position $X_0$ and outgoing momentum $p_0$ on algebraic patches and all its positions and momenta rational in the Cartesian coordinates of $(X_0,p_0)$. The existence of open families of period at least four with nonrational propagation remains open.

**Theorem 5.** For arbitrary smooth reversible strongly convex planar norms and positively curved tables, the six fourth-order graph jets determine the six analytic contact germs at almost every orbit of an open triangular family. Section 14 gives generic measure-zero results and a finite algebraic existence criterion. Feasibility remains undetermined.

## Reproduction

From the repository root run all checks offline with Python 3.8 or later, the standard library and assertions enabled.

```sh
./verify/verify.sh
```

The runner sets `OMP_NUM_THREADS=1` and stops on the first failed check. Its output is recorded in [VERIFIED.log](verify/VERIFIED.log).

- [verify.py](verify/verify.py) independently checks the nonagon over the field generated by $2\cos(\pi/18)$, including both terminal chord identities after clearing denominators.
- [verify_v3.py](verify/verify_v3.py) covers the closed nonagon square by 256 rational interval boxes. For the 44-flight example it checks 1,892 strict vertex-versus-support inequalities, compares 946 pairs of directions and solves the position equations at the center and one noncentral tuple. They do not test whether two flight segments intersect in space. It also checks the circular switch identity, selected dimensions, a 17-lap example and planar triangle identities. The separate slope calculation tests the consistency of supplied truncated series and simplifies two supplied expressions.
- [verify_tail1.py](verify/verify_tail1.py) performs twelve exact algebra checks for the triangular return, its sharpness examples and the local quadric calculations. Checks 4–7 cover the angular identities used in Section 11.

Section 16 distinguishes these finite calculations from the proofs of smooth completion, convergence, openness, uniform estimates, duality and the algebraic chord lemma. To rebuild the paper, run `tectonic main.tex` from the repository root.
