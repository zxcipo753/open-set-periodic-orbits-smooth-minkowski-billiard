# An open set of periodic orbits in a smooth convex Minkowski billiard

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact verification](verify/verify.py) · [Run log](verify/VERIFIED.log)

## The result

We construct a reversible norm on the plane whose unit circle is smooth with everywhere positive curvature. On a bounded convex table with globally smooth boundary, the ninth iterate of the Minkowski billiard map fixes a nonempty open set pointwise. Every trajectory in the family is transverse, has least period nine and has Minkowski perimeter nine. The periodic sets have positive measure on the collision section and in the unit interior phase space.

The two chains of a reference nonagon carry independent momentum parameters. At their common endpoints a cubic support function separates the signed action into two one-variable terms. Corrections to the momenta along the straight contacts make the action constant. Its two derivatives then force both chains to close.

The trajectories meet two strictly convex arcs and seven straight segments. The construction leaves the strictly convex table case open.

## Reproduction

Run the following commands from the repository root. The verifier requires Python 3.8 or later with assertions enabled and uses only the standard library. The paper builds with Tectonic.

```sh
python3 verify/verify.py
tectonic -X compile main.tex
```

The [verifier](verify/verify.py) works over $\mathbb{Q}(2\cos(\pi/18))$ with polynomial variables $t$ and $z=s-1$. It checks the reference geometry, central signs, momentum and support identities, constant action and both stationarity sums. It also propagates both chains with denominators cleared, checks the final chords, and tests the two nonzero factors of the collision-coordinate Jacobian at the center.

Sections 5 and 6 give the analytic arguments for smooth extension, convexity, first collisions, openness and positive measure. The proof in the paper is self-contained.
