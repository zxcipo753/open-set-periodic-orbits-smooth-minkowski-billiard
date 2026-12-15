# Open sets of periodic orbits in smooth Minkowski billiards

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
Version 2.0.0 · December 16, 2026 · [Citation metadata](CITATION.cff)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Run both checks](verify/verify.sh) · [Run log](verify/VERIFIED.log)

## Main results

For every $d\ge 2$, there are smooth reversible strongly convex norms converging to the Euclidean norm in $C^\infty(S^{d-1})$ for which the billiard map on a suitable table has an open family of regular periodic orbits. Every table is bounded and connected with smooth boundary. Each family fills an open subset of the full $2(d-1)$-dimensional outgoing section and gives a positive-measure set of periodic interior states.

| Theorem | Dimension and table | Conclusion |
| --- | --- | --- |
| 1a | Plane, convex | Least period nine and Minkowski perimeter nine. The trajectories meet two curved arcs and seven straight segments. |
| 1b | $d\ge3$, connected boundary | Least period at most $2(d-1)(10d+1)$. A rational construction in dimension three has 50 flights. |
| 1c | Plane, convex | $C^2(S^1)$ convergence of the norms, with least periods $4n+1$ for $n\ge2$. |
| 1c | Plane, interior obstacles | $C^\infty(S^1)$ convergence of the norms, with least periods $16N+25$ for sufficiently large $N$. |
| 1d | $d\ge3$, connected boundary | $C^\infty(S^{d-1})$ convergence of the norms. |

The tables and the periods vary in the approximation results. These constructions leave open the exactly Euclidean case, the strictly convex table case and smooth approximation with convex tables.

## Construction

The reflection law fixes tangential momentum at each contact. We prescribe the momenta first and make the signed action constant before solving for the impact positions. Its derivatives force the final chords in the planar construction and identify the dependent equations of the full position system in higher dimensions.

For smooth approximation, a sequence of four flat reflections changes the momentum coordinates slightly. Repeating the sequence produces a prescribed change, and reversing it restores the input coordinates. Two central flights account exactly for the action of every short auxiliary flight. Only a fixed finite set of momentum patches needs to be perturbed.

## Reproduction

Run the following commands from the repository root. The verification programs require Python 3.8 or later with assertions enabled and use only the standard library.

```sh
./verify/verify.sh
tectonic main.tex
```

The [planar program](verify/verify.py) checks the nonagon in $\mathbb{Q}(\rho)[t,z]$, where $\rho=2\cos(\pi/18)$. It tests the momentum and support identities, constant action, both stationarity sums, the two independently prescribed terminal chords after clearing denominators, central signs and the section Jacobian.

The [three-dimensional program](verify/verify_d3.py) constructs the 50-flight polygon over $\mathbb{Q}$, checks the flat coefficient laws and reference geometry, and certifies rank 96 for the 100 scalar position equations by reduction modulo a prime. It propagates the center and $10^{-12}(1,-2,3,-4)$ in the order $(t_1,t_2,z_1,z_2)$. At both samples it tests every chord, immersion on every edge, all 2,400 nonincident vertex–line pairs, crossing and curvature signs, positive orientation and action four.

Section 11 specifies the finite checks. The existence of open neighborhoods, the global norm and table constructions, connectedness of the boundary in higher dimensions and convergence of the norms are proved analytically.
