# Milestone log

## Closed theorem

The unpruned IID Syracuse law has a uniform primitive pointwise polynomial Fourier bound for every mean $\alpha>\log_2 3$. Two fresh exponent orders $(1,2)$ and $(2,1)$ share a terminal frequency. The valuation overshoot gives a positive probability of reaching a scale where their phases separate. The stopped recurrence uses the factor $1-\delta(1-f)$, with $f$ an upper bound on escape failure. Four rational certificates check the depth induction.

## Barriers

| Approach | Obstruction and scope |
|---|---|
| Unconstrained IID Haar $L^2$ | Two independent exponent strings coincide with probability $(p/(2-p))^d$. Each match forces a residue collision, so normalized collision energy is at least $(3p/(2-p))^d$. The base equals one at zero tilt and exceeds one at every positive tilt. The lower bound leaves divergence at zero tilt undecided. The mod-3 marginal already gives a positive TV distance from uniform on the units. |
| Shannon entropy | For $\alpha<\alpha_{\rm ent}\approx1.641794$, source entropy is below $\log3$. Typical exponent strings map to a vanishing fraction of residues, forcing TV from uniform to tend to one. Relative entropy grows at least linearly by the source entropy bound. |
| Fixed-sum Haar $L^2$ | Conditioned strings with a common suffix of length $j$ collide modulo $3^j$, even with different prefixes. At $1<\alpha<2$, the log growth exponent of the suffix lower bound has positive derivative $\log(3/(2\alpha-1))$ at zero suffix fraction after choosing the collision-tilted suffix mean. A sufficiently small fixed suffix fraction gives exponential growth. The argument leaves $\alpha=2$ open. |
| Spatial $L^r$ contraction | Distinct inverse branches can add coherently. Spike and two-spike comb tests motivated the obstruction. Certified expanding witnesses for tested weighted primitive $L^2$ operators exclude uniform contraction at $k=1,2,3$. A masked $L^r$ contraction appeared at one setting, but the removed-shell estimate did not close. These results do not settle $L^r$ regularity of the invariant tilted laws. |
| Fixed-step Fourier renewal | At $\xi_d=2^d\bmod3^d$, each fixed $k$-step itinerary with total exponent at most $d$ has a phase tending to one. The probability of totals above $d$ tends to zero, so the grouped $k$-step triangle bound tends to one. The overshoot proof uses a stopping horizon that grows with depth. |
| Finite ghost handoffs | A finite parity itinerary specifies a unique residue class modulo a power of two. Alternating expanding words with exact peel-offs gives arbitrarily deep finite positive growth chains. A positive integer realizing an infinite chain requires a separate argument. |

## Open links

A pointwise polynomial bound leaves exponentially many primitive frequencies to sum. Weighted-shell summability for the Lindley-pruned tilted law and deterministic natural-density implications therefore remain separate proof obligations.
