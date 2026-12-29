# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This guide summarizes the mathematical architecture behind the 121 formalized
theorems in [`Challenge.lean`](../Challenge.lean) and
[`Solution.lean`](../Solution.lean).

## 1. Canonical Dyson heat kernel and observables

Fix dimension $D \in \{2, 3\}$, box period $L > 0$, temperature $T = \beta^{-1} > 0$,
and particle number $N = n + 1 \ge 1$ on $Q = [0, L)^D$. Starting from the free
Gaussian kernel
$G_t(X, Y) = \prod_{i=1}^N (4\pi t)^{-D/2} \exp(-\lVert Y_i - X_i \rVert^2 / (4t))$
(kinetic energy $-\Delta$ per particle) and integer-cutoff pair energy
$U_m(X) = \tfrac{1}{2} \sum_{i \ne j} \min(v_{\mathrm{per}}(X_i - X_j), m)$
(with $`v_{\mathrm{per}}(z) = v(\lVert z \rVert_{\mathbb{T}_L})`$ in $D = 2$ and
periodic-image summation $`\sum_{u \in \mathbb{Z}^3} (v(z + L u) + v(-(z + L u)))/2`$
in $D = 3$), the Dyson series $K_t^{(0)} = G_t$,

$$
K_t^{(k+1)}(X, Y) = -\int_0^t ds \int_{\mathbb{R}^{DN}}
  G_s(X, Q')\, U_m(Q')\, K_{t-s}^{(k)}(Q', Y)\, dQ',
$$

converges absolutely to a strictly positive kernel bounded above by $G_t$,
agreeing with the untruncated bounded potential once $m \ge \sup v_{\mathrm{per}}$.
Defining the lifted trace
$q(\pi, u) = \int_{Q^N} K_\beta(X, X \circ \pi + L u)\, dX$ and total winding
$W = \sum_{i=1}^N u_i \in \mathbb{Z}^D$, the twisted partition function is
$Z_N(\theta z) = (N!)^{-1} \sum_{\pi, u} e^{-\mathrm{i}\theta (z \cdot W)} q(\pi, u)$.
Symmetry under $u \mapsto -u$ forces $Z_N(\theta z) \in \mathbb{R}$, and
Cauchy–Schwarz / Gaussian domination gives strict positivity
$\mathrm{Re}\, Z_N(\theta z) > 0$, the diamagnetic inequality
$0 \le F_N(\theta z) - F_N(0) \le (N / L^2) \lVert z \rVert^2 \theta^2$, and
the exact finite-volume winding-variance formula

$$
f_s(z) = \frac{L^2}{2N} \left.\frac{d^2}{d\theta^2} F_N(\theta z)\right\vert_{\theta = 0}
       = \frac{L^2 T}{2N}\, \mathbb{E}_N\bigl[(z \cdot W)^2\bigr]
       \in \bigl[0, \lVert z \rVert^2\bigr]
$$

([`Gas/Physics.lean`](../Gas/Physics.lean), [`Gas/Angles.lean`](../Gas/Angles.lean),
[`Bulk/TwistFormula.lean`](../Bulk/TwistFormula.lean)). Opening one coordinate
yields $\gamma(x, y) \in [0, N / L^D]$ with diagonal $\gamma(x, x) = N / L^D$;
nonnegativity of $\gamma$ and translation invariance imply via Cauchy–Schwarz
that the $L^2$-normalized constant orbital $L^{-D/2}$ maximizes
$\lvert \langle \psi, \gamma \psi \rangle \rvert \le n_0 = \int_Q \gamma(0, y)\, dy$
([`Gas/Maximal.lean`](../Gas/Maximal.lean), [`Bulk/Maximal.lean`](../Bulk/Maximal.lean)).

## 2. Two-dimensional high-density unit-disk BKT transition

For $v_\rho(r) = \rho^{-1} \mathbf{1}_{r \le 1}$ held fixed during $L \to \infty$:

1. **Low-temperature BKT phase ($0 < T \le \Theta$, $`\rho \ge \rho_0(\Theta)`$).**
   Local particle-count comparisons control overcrowding and deficits on unit
   cells, extracting $\Omega(\rho)$ binary routing choices per cell on short
   time intervals. The planar dependent-mask and multiscale charge-repair
   framework in [`BoseGas2D/Planar/`](../BoseGas2D/Planar/) controls open
   dipole tests and winding tests; conditional winding variances add across
   time intervals to retain the $\beta = 1/T$ factor, yielding $f_s \ge a$ and
   quadratic twist rigidity throughout $[-\pi, \pi]^2$ ([`Gas/Rigidity.lean`](../Gas/Rigidity.lean)).
   In the open-endpoint comparison, counting eligible labels at the cut offsets
   the marking probability, producing the prefactor linear in $\rho$ and
   $1/\rho$ scaled exponents
   $d_1 \rho (1 + R)^{-W/\rho} \le \gamma(x, y) \le C \rho (1 + R)^{-\nu T / \rho}$
   with a single box threshold $L_0(\Theta)$ chosen before $(\rho, T)$
   ([`Bulk/SheetPhysical.lean`](../Bulk/SheetPhysical.lean),
   [`BoseGas2D/Gas/LowTemperature.lean`](../BoseGas2D/Gas/LowTemperature.lean)).
   Combining the Gaussian upper bound with finite-twist lower bounds gives
   pointwise winding-sector bounds up to linear radius $a \rho / T$, Galilean
   boost shifts, and probability $\ge 1 - C T / \rho$ of a winding cycle longer
   than $\varepsilon L$ ([`Gas/WindCycles.lean`](../Gas/WindCycles.lean)).
2. **High-temperature normal phase and ordered endpoints.**
   Inserting closed $k$-cycles yields an area-normalized lower contribution
   $T \exp[-(\pi R_0 k + k^2 / \rho)/T] / (4\pi k)$, driving a recurrence that
   bounds $Z_{N-j} / Z_N$ exponentially in $j$ while retaining all physical
   cycle lengths. Optimizing the truncation yields exponential decay of $f_s$
   in $L$, exponential decay of $\gamma$ in $R$, bounded spatial moments and
   correlation length, and a finite exponential tagged-cycle moment for
   $T \ge 4\pi \rho / (\log \rho - \log \log \rho + \log 4)$ at $\rho \ge e^{32}$
   ([`Gas/Correction.lean`](../Gas/Correction.lean), [`Gas/Diagnostics.lean`](../Gas/Diagnostics.lean)).
   Incompatibility of $f_s \ge a$ and $f_s \le C e^{-c L}$ along
   $N = \lfloor \rho L^2 \rfloor + 1$ orders $T_-(\rho) \le T_+(\rho)$
   ([`BoseGas2D/Gas/Transition.lean`](../BoseGas2D/Gas/Transition.lean)).
3. **All-temperature absence of BEC.**
   At every fixed $\rho \ge 1$ and $T > 0$, a dyadic grid upper estimate gives
   $\lvert \gamma(x, y) \rvert \le C (1 + R)^{-\nu}$ for some $\nu > 0$.
   Splitting the row integral at radius $\sqrt{L}$ and applying a Schur-test
   domination proves $\lvert \langle \psi, \gamma \psi \rangle \rvert \le D L^{2 - \alpha}$
   ($\alpha = \min(1, \nu / 2) > 0$) for every measurable $L^2$-normalized
   orbital $\psi$ ([`Gas/AnyOrbital.lean`](../Gas/AnyOrbital.lean)).

## 3. Three-dimensional simultaneous order: dilated, cold, and thermal regimes

Fix a bounded, measurable, even, nonnegative, finite-range potential $v$ on
$\mathbb{R}^3$ with $I = \int v > 0$ (no radial symmetry).

1. **General non-radial profiles and high-density dilation.**
   Local single-particle translations and spatial-thermal rescaling remove
   positivity near the origin, treating arbitrary $I > 0$ profiles $g w / \rho$
   at small coupling $g$ and high density $\rho$ ([`Bulk/DilateGeneral.lean`](../Bulk/DilateGeneral.lean)),
   with an explicit non-radial clipped ball $\lVert x \rVert \le 1, \lvert x_0 \rvert \le 9/10$
   ([`Bulk/Clipped.lean`](../Bulk/Clipped.lean), [`Bulk/Macro.lean`](../Bulk/Macro.lean)).
   Intersecting families of three-dimensional cubical currents replace the 2D
   planar current tests, yielding uniform directional twist rigidity and
   distance-independent lower bounds on $\gamma(x, y)$ together with macroscopic
   physical permutation cycles on directed wiring graphs.
2. **Cold dilute regime ($0 < T \le A d$, fixed $v$).**
   Rescaling space by $b = \sqrt{I d}$ sends $L \mapsto X = L \sqrt{I d}$,
   $d \mapsto \rho' = d / b^3$, $T \mapsto T' = T / b^2 \le A / I$, and
   $v'(x') = b^{-2} v(x'/b)$ of integral $1/\rho'$. Keeping distinct bridge
   endpoints separated by more than twice the rescaled range converts the
   $t^{-3/2}$ three-dimensional contact singularity into an integrable $t^{-1/2}$
   bound governed solely by $\int v'$. Choosing $\Omega(\rho')$ path groups per
   site yields density-independent `orderBounds` (including pointwise ODLRO
   $\gamma \ge c d$), `twistBounds`, canonical free-energy scaling
   $\Theta(d^2 L^3)$, one-particle chemical potential $\Theta(d)$, and central,
   rare, linear, and Galilean-boosted winding-sector theorems
   ([`Bulk/ColdPhysical.lean`](../Bulk/ColdPhysical.lean),
   [`Bulk/BatchPhysical.lean`](../Bulk/BatchPhysical.lean),
   [`Bulk/RatioChemical.lean`](../Bulk/RatioChemical.lean),
   [`Bulk/LapNear.lean`](../Bulk/LapNear.lean)).
3. **Thermal-scale simultaneous order ($T^{3/2} \le \theta d$, fixed $v$).**
   Across $b d \le T$, $T^{3/2} \le \theta d$, uniform two-sided canonical
   chemical potential bounds $a \rho \le T \log(Z_{N-1}/Z_N) \le (2 I + \eta) \rho$
   ([`Bulk/ReefPhysical.lean`](../Bulk/ReefPhysical.lean)) feed into exponential
   upper and lower local-density moments ([`Bulk/CurrentPhysical.lean`](../Bulk/CurrentPhysical.lean),
   [`Bulk/DunePhysical.lean`](../Bulk/DunePhysical.lean)), close-pair packing-loss
   bounds ([`Bulk/FenPhysical.lean`](../Bulk/FenPhysical.lean)), and multi-slice
   confined permutation segments ([`Bulk/LockPhysical.lean`](../Bulk/LockPhysical.lean)).
   Positive integral decompositions then establish:
   * density-uniform macroscopic cycles via marked-pair diagonal subtraction
     ([`Bulk/JunctionCycles.lean`](../Bulk/JunctionCycles.lean));
   * uniform BEC $n_0 / N \ge b_0$ via cut-endpoint volume integration
     ([`Bulk/LobbyThermal.lean`](../Bulk/LobbyThermal.lean));
   * density- and temperature-uniform directional stiffness by taking
     $f = \lfloor \kappa \sqrt{d} / T \rfloor$ groups of paths per site and
     screening rows whose summed heat-kernel contact cost with neighboring
     endpoints exceeds $\varepsilon$, bounding rejected-site shortages without
     independence assumptions ([`Bulk/BundlesResult.lean`](../Bulk/BundlesResult.lean)).

## 4. Superfluid stiffness up to $(1 - \varepsilon) T_{\mathrm{id}}(\rho)$

Fix $0 < \varepsilon < 1$ and $\Delta = 1 - (1 - \varepsilon)^{3/2}$. The
thermal-scale theorem covers $T^{3/2} \le \theta \rho$. On the remaining band
$\theta \rho \le T^{3/2}$ and $T \le (1 - \varepsilon) T_{\mathrm{id}}(\rho)$,
set $d = (1 + \Delta/4)\rho$, $e = \Delta / 256$, $d_c = x_c T^{3/2}$, and
$u = d / T$, so $d_c + 35 e d \le N / L^3 \le (1 - 4 e) d$.

1. **Global short-cycle supply and matched open-path / closed-cycle comparison.**
   Global exponential tails on cycles of length $\le B$ ([`Bulk/ShorePhysical.lean`](../Bulk/ShorePhysical.lean))
   retain the exact ideal leading density $d_c$, guaranteeing a positive global
   fraction of labels on cycles longer than $k$. On a finite even time grid,
   let $\nu_q$ be the sum of interaction-weighted free loop measures of lengths
   $1, \dots, q$ divided by length, and define
   $B(X) = \int (1 - e^{-V(X, \omega)})\, d\nu_q(\omega)$. Expanding the removal
   of contacts with physical short cycles places the *same* functional $B(X)$ on
   both open-chain removal and closed-cycle insertion, with double-hit errors
   controlled by taking $q u \le \delta$ small. Comparing marked sums across
   particle numbers $N + k$ through $N + k + 2 p q$ forces the weighted
   open-chain row integral $S$ (carrying $e^{-A(X) - B(X)}$) above
   $P e^{-k x_N}$ (with $`x_N = \log(Z_{N-1} / Z_N)`$) for arbitrarily large $P$
   once $K \le k u \le 2 K$ is large and $q u \le \delta$ is small.
2. **Confinement, seam control, fixed particle number extraction, and near-ideal stiffness.**
   Closing $h \approx \beta^{1/8}$ (a power of two) confined chains in a ball
   of radius $A_0 / \sqrt{d}$ produces a cycle of length $\ell = h k > q$ whose
   internal seam repulsion vanishes as $d \downarrow 0$. Restoring short loops
   yields an insertion inequality for the time-averaged occupation $W_q$ of
   long-cycle labels in $m$ disjoint balls; weighting particle numbers by a
   piecewise-linear log weight centered at $N$ extracts the fixed $N$ estimate
   $Z_{N, \mathrm{grid}}[e^{-a W_q}] \le e^{-a m / (16 b')} Z_N$. Rotating the
   time origin, removing the time grid at fixed $N$, and applying the
   critical-density packing bound ([`Bulk/ReturnsPhysical.lean`](../Bulk/ReturnsPhysical.lean))
   yields `bulk_near_ideal_long_packing` ([`Bulk/NearIdealPacking.lean`](../Bulk/NearIdealPacking.lean)).
   Feeding these separated long-cycle labels into the contact-screened
   many-path twist construction proves `bulk_near_ideal_stiffness`
   ([`Bulk/NearIdealStiffness.lean`](../Bulk/NearIdealStiffness.lean)).
3. **Thermodynamic directional response boundaries.**
   Along the joint filter $L \to \infty$, $N / L^3 \to \rho$, combining the
   lower bound $Y_-(\rho, T) \ge c \rho$ for $T \le (1 - \varepsilon) T_{\mathrm{id}}(\rho)$
   with the uniform normal bound $Y_+(\rho, T) = 0$ for
   $T \ge (1 + \varepsilon) T_{\mathrm{id}}(\rho)$ ([`Bulk/ThermalNormal.lean`](../Bulk/ThermalNormal.lean))
   forces $(1 - \varepsilon) T_{\mathrm{id}}(\rho) \le T_-(\rho) \le T_+(\rho) \le (1 + \varepsilon) T_{\mathrm{id}}(\rho)$
   and $\lim_{\rho \downarrow 0} T_\pm(\rho) / T_{\mathrm{id}}(\rho) = 1$
   ([`Bulk/HelicityWindow.lean`](../Bulk/HelicityWindow.lean),
   [`Bulk/HelicityLimit.lean`](../Bulk/HelicityLimit.lean)).

## 5. Upper envelopes and Poisson–Dirichlet exchange-cycle laws

1. **All-temperature upper envelopes.**
   Partitioning midpoints into cells of diameter $\le \lambda \sqrt{t}$,
   exchanging two coordinates one at a time via broadened free heat kernels,
   and noting that composition with a transposition toggles common-cycle
   membership yields $P_2 \le 1/2 + o(1)$ and integral upper comparisons for
   convex functionals $t f(t)$ ([`Bulk/HalfUpper.lean`](../Bulk/HalfUpper.lean),
   [`Bulk/CutUpper.lean`](../Bulk/CutUpper.lean)). Combining with uniform
   pressure comparison against the ideal gas ([`Bulk/WarmPressure.lean`](../Bulk/WarmPressure.lean))
   and the exact exponential source bound $e^{s n_0} Z_v(N) \le \sum_{k=0}^N e^{s k} Z_0(N - k)$
   ([`Bulk/SurfFinite.lean`](../Bulk/SurfFinite.lean)) yields the uniform
   all-temperature envelopes $P_2 \le r^2 / 2 + o(1)$,
   $\mathbb{E}[(\ell_{\mathrm{tag}} / N)^k] \le r^{k+1} / (k+1) + o(1)$, and
   $n_0 / N \le r + o(1)$ ([`Bulk/RibbonCorollary.lean`](../Bulk/RibbonCorollary.lean),
   [`Bulk/SurfPhysical.lean`](../Bulk/SurfPhysical.lean)).
2. **Matching lower bound, Ewens partitions, $\mathrm{PD}(1)$, and winding independence.**
   In the cold dilute regime $0 < T \le A d$, the positive-semidefinite
   indicator matrix $`\mathbf{1}_{i \sim_\pi j}`$ on directed routing graphs
   compares global cycle counts to local vertex exchanges; retaining one-row
   and two-row terms in the positive expansion gives $\mathbb{E}\sum_C \lvert C \rvert^2 \ge (1/2 - o(1)) N^2$,
   matching the upper bound and establishing $P_2 \to 1/2$
   ([`Bulk/BrightPhysical.lean`](../Bulk/BrightPhysical.lean)). Controlling
   local-versus-global pair-count variance identifies the uniform tagged-length
   limit ([`Bulk/PearlPhysical.lean`](../Bulk/PearlPhysical.lean)) and the
   Ewens(1) $k$-sample total-variation limit ([`Bulk/EwensFinite.lean`](../Bulk/EwensFinite.lean)).
   Approximating full ranked cycle masses from finite samples proves $\ell^1$
   bounded-Lipschitz convergence to stick-breaking $\mathrm{PD}(1)$
   ([`Bulk/RanksPhysical.lean`](../Bulk/RanksPhysical.lean)). Finally,
   winding-preserving local exchanges on the covering space establish
   asymptotic independence from $W$ ([`Bulk/GalePhysical.lean`](../Bulk/GalePhysical.lean)),
   invariance under $(z \cdot W)^2$ stiffness reweighting
   ([`Bulk/GustPhysical.lean`](../Bulk/GustPhysical.lean)), and pointwise
   conditional $P_2 \to 1/2$ and $\mathrm{PD}(1)$ limits at every central
   winding $w$ including $w = 0$ ([`Bulk/AgatePair.lean`](../Bulk/AgatePair.lean),
   [`Bulk/OpalPhysical.lean`](../Bulk/OpalPhysical.lean)).
