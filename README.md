# Superfluid Stiffness and Poisson–Dirichlet Exchange Cycles in Continuum Bose Gases

Consider canonical $N$-particle continuum Bose gases on $D$-dimensional periodic
tori $Q = [0, L)^D$ ($D \in \{2, 3\}$) with kinetic energy $-\Delta$ per
particle (units $\hbar^2 / (2m) = 1$, thermal de Broglie wavelength
$\lambda_\beta = \sqrt{4\pi / T}$ at temperature $T = \beta^{-1} > 0$). All
physical observables are constructed directly from convergent, positive,
Bose-symmetrized periodic Dyson heat-kernel expansions without assuming an
external operator-theoretic representation. Starting from the free $N$-particle
Gaussian kernel $G_t(X, Y) = \prod_{i=1}^N (4\pi t)^{-D/2} \exp(-\lVert Y_i - X_i \rVert^2 / (4t))$
and bounded pair-interaction energy $U_m(X) = \tfrac{1}{2} \sum_{i \ne j} \min(v_{\mathrm{per}}(X_i - X_j), m)$,
the Dyson series $K_t = \inf_{m \in \mathbb{N}} \sum_{k=0}^\infty K_t^{(k)}$
defines the nonnegative periodic transition density $q(\pi, u)$ for each
physical endpoint permutation $\pi \in S_N$ and integer winding lift
$u \in (\mathbb{Z}^D)^N$ (with total winding $W = \sum_{i=1}^N u_i \in \mathbb{Z}^D$):

$$
q(\pi, u) = \int_{Q^N} K_\beta\bigl(X, X \circ \pi + L u\bigr)\, dX,
\qquad
Z_N(\theta z) = \frac{1}{N!} \sum_{\pi \in S_N} \sum_{u \in (\mathbb{Z}^D)^N}
  e^{-\mathrm{i}\theta (z \cdot W)} q(\pi, u).
$$

The canonical joint law of $(\pi, u)$ is $q(\pi, u) / (N! \thinspace Z_N(0))$,
retaining the physical permutation orbits (Feynman exchange cycles). Opening one
coordinate defines the canonical one-body density matrix $\gamma(x, y)$ with
normalization $\int_Q \gamma(x, x)\, dx = N$, and the occupation of the
constant zero-momentum orbital is $n_0 = \int_Q \gamma(0, y)\, dy$ (proved to
attain the maximum $\lvert \langle \psi, \gamma \psi \rangle \rvert$ over all
$L^2(Q)$-normalized measurable orbitals $\psi$). For any direction
$z \in \mathbb{R}^D$, the twisted free energy is
$F_N(\theta z) = -T \log \mathrm{Re}\, Z_N(\theta z)$ and the finite-volume
directional superfluid fraction is

$$
f_s(z) = \frac{L^2}{2N} \left.\frac{d^2}{d\theta^2} F_N(\theta z)\right\vert_{\theta = 0}
       = \frac{L^2 T}{2N}\, \mathbb{E}_N\bigl[(z \cdot W)^2\bigr],
\qquad
0 \le f_s(z) \le \lVert z \rVert^2.
$$

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves **121 public
theorems** (32 in two dimensions and 89 in three dimensions) organized around
three main physical results, using only Lean's three standard axioms:

**1. Three-dimensional superfluid stiffness up to any fixed fraction of the ideal critical temperature.**
Fix a bounded, measurable, even, nonnegative, finite-range pair potential
$v : \mathbb{R}^3 \to [0, \infty]$ with positive integral
$I = \int_{\mathbb{R}^3} v > 0$, summing over all periodic images. No radial
symmetry, positivity near the origin, or Fourier sign condition is assumed. Let
$x_c = \sum_{k=1}^\infty (4\pi k)^{-3/2}$ and
$T_{\mathrm{id}}(\rho) = (\rho / x_c)^{2/3}$. For every fixed
$0 < \varepsilon < 1$ with $\Delta = 1 - (1 - \varepsilon)^{3/2}$, there exist
$\rho_0, c > 0$ depending only on $(v, \varepsilon)$ such that for all
$0 < \rho \le \rho_0$, all $0 < T \le (1 - \varepsilon) T_{\mathrm{id}}(\rho)$,
all sufficiently large $L \ge L_0(v, \varepsilon, \rho, T)$, all particle
numbers $N$ with $\lvert N / (\rho L^3) - 1 \rvert \le \Delta / 8$, and every
direction $z \in \mathbb{R}^3$ (`bulk_near_ideal_stiffness`),

$$
c \rho \lVert z \rVert^2
  \le \frac{\mathbb{E}_N\bigl[(z \cdot W)^2\bigr]}{\beta L}
  = 2 \frac{N}{L^3} f_s(z)
  \le 2 \frac{N}{L^3} \lVert z \rVert^2,
$$

together with $f_s(z) \ge c \lVert z \rVert^2$ and quadratic twist rigidity
$F_N(\theta z) - F_N(0) \ge 2 c \rho L \lVert z \rVert^2 \theta^2$ throughout
the fundamental cube $\lvert \theta z_i \rvert \le \pi$. Taking the
thermodynamic lower limit $Y_-(\rho, T)$ of the minimal unit-direction response
and upper limit $Y_+(\rho, T)$ of the maximal unit-direction response along
$L \to \infty$, $N / L^3 \to \rho$, and defining
$T_-(\rho) = \inf\{T > 0 : Y_-(\rho, T) = 0\}$ and
$T_+(\rho) = \sup\{T > 0 : Y_+(\rho, T) > 0\}$, both boundaries satisfy
$(1 - \varepsilon) T_{\mathrm{id}}(\rho) \le T_-(\rho) \le T_+(\rho) \le (1 + \varepsilon) T_{\mathrm{id}}(\rho)$
at small $\rho$ and converge in ratio to the ideal critical temperature
(`bulk_helicity_envelopes`, `bulk_dilute_boundaries`):

$$
\lim_{\rho \downarrow 0} \frac{T_-(\rho)}{T_{\mathrm{id}}(\rho)} = 1,
\qquad
\lim_{\rho \downarrow 0} \frac{T_+(\rho)}{T_{\mathrm{id}}(\rho)} = 1,
$$

without assuming temperature monotonicity or equality of $T_-(\rho)$ and
$T_+(\rho)$ at fixed density.

**2. Simultaneous 3D superfluidity, BEC, and Poisson–Dirichlet exchange-cycle laws.**
For the same fixed non-radial repulsion $v$ ($I > 0$), there exist
$\theta, d_0, a, b_0, \eta > 0$ depending only on $v$ such that for all
$0 < d \le d_0$ and $0 < T$ with $T^{3/2} \le \theta d$, in large boxes with
$d L^3 / 2 \le N \le 2 d L^3$ we simultaneously obtain (`bulk_uniform_thermal_stiffness`)
uniform directional stiffness $f_s(z) \ge (a/2) \lVert z \rVert^2$, quadratic
twist rigidity, macroscopic Bose–Einstein condensation $n_0 / N \ge b_0$,
same-cycle pair probability $P_2 = \mathbb{E}[\sum_C \lvert C \rvert(\lvert C \rvert - 1) / (N(N-1))] \ge \eta^2 / 2$,
and macroscopic tagged and longest cycle probabilities
$\mathbb{P}(\ell_{\mathrm{tag}} \ge \eta N) \ge \eta$,
$\mathbb{P}(\ell_{\max} \ge \eta N) \ge \eta$. In the colder dilute regime
$0 < T \le A d$ (any fixed $A > 0$), a single scaled box condition
$L \sqrt{I d} \ge K$ additionally yields pointwise off-diagonal long-range order
$c d \le \gamma(x, y) \le N / L^3$ (`bulk_fixed_boxes`), chemical-potential and
free-energy scaling of order $d$, and Gaussian winding-sector control. Taking
$d \downarrow 0$ and $L \sqrt{I d} \to \infty$ uniformly over $0 < T \le A d$:

* $P_2 \to 1/2$ (`bulk_fixed_pair_limit`) and $\ell_{\mathrm{tag}} / N$
  converges uniformly in threshold to $\mathrm{Uniform}[0, 1]$ (`bulk_fixed_tag_limit`);
* the cycle partition of $k$ independent uniform labels drawn with replacement
  converges in total variation to the Ewens(1) uniform-permutation partition
  (`bulk_fixed_ewens`);
* the full ranked vector of normalized cycle lengths converges in $\ell^1$
  bounded-Lipschitz metric to Poisson–Dirichlet $\mathrm{PD}(1)$ constructed via
  stick-breaking with almost sure unit total mass (`bulk_fixed_poisson_dirichlet`);
* ranked cycle lengths are asymptotically independent of total winding $W$
  (`bulk_fixed_joint_ranks`), retain the exact $\mathrm{PD}(1)$ limit under
  directional stiffness reweighting by $(z \cdot W)^2$ (`bulk_fixed_response_cycles`),
  and obey the exact $P_2 \to 1/2$ and $\mathrm{PD}(1)$ limits conditionally at
  every central winding point $\max_i \lvert w_i \rvert \le H \sqrt{d L / T}$,
  including $w = 0$, once $(d, T)$ are fixed and $L$ is sufficiently large
  (`bulk_fixed_pinned_pair_limit`, `bulk_fixed_pinned_ranks`).

Across all positive temperatures and all repulsive potentials (including the
ideal gas $I = 0$), writing $\hat{d} = N / L^3$ and
$`r = (1 - x_c T^{3/2} / \hat{d})_+`$, small $\hat{d} I^3$ and large $N$ yield
uniform upper bounds $P_2 \le r^2 / 2 + o(1)$,
$`\mathbb{E}[(\ell_{\mathrm{tag}} / N)^k] \le r^{k+1} / (k + 1) + o(1)`$, and
$n_0 / N \le r + o(1)$ (`bulk_pair_envelope`, `bulk_moment_envelope`,
`bulk_occupation_envelope`), while above $(1 + \varepsilon) T_{\mathrm{id}}(d)$
stiffness, correlations, and cycle tails decay exponentially uniformly in
$(v, \rho, T)$ (`bulk_uniform_normal`). At fixed thermal density
$N / (\sqrt{T} L)^3 \to x > 0$, we identify the limiting fugacity
$Z_{N-1} / Z_N \to z$, all finite-length cycle fractions, and exponential
concentration (`bulk_activity`, `bulk_cycle_tail`, `bulk_cycle_concentration`).
We also establish simultaneous order, rigidity, and two-phase separation for
high-density dilated potentials $g w / \rho$, including an explicit non-radial
clipped-ball example (`caps_nonradial`, `caps_simultaneous`, `bulk_two_phases`).

**3. Two-dimensional high-density unit-disk BKT phase and absence of condensation.**
On the square torus $[0, L)^2$ with $v_\rho(r) = \rho^{-1} \mathbf{1}_{r \le 1}$
held fixed during $L \to \infty$, for any temperature ceiling $\Theta > 0$ and
sufficiently high target density $\rho \ge \rho_0(\Theta)$, a common box
threshold $L_0(\Theta)$ gives uniformly for $0 < T \le \Theta$ and
$\rho L^2 / 2 \le N \le 2 \rho L^2$ (`unit_disk_boxes`): isotropic positive
stiffness $f_s \ge a$, two-sided power-law bounds
$d_1 \rho (1 + R)^{-W/\rho} \le \gamma(x, y) \le C \rho (1 + R)^{-\nu T / \rho}$,
quadratic twist rigidity on $[-\pi, \pi]^2$, Gaussian winding-sector bounds,
diverging second-moment correlation length (`unit_disk_low_moments`), and long
winding cycles (`unit_disk_winding_cycles`). For $\rho \ge e^{32}$ and
$T \ge 4\pi \rho / (\log \rho - \log \log \rho + \log 4)$, stiffness and
correlations decay exponentially with bounded spatial moments, bounded
correlation length, and finite exponential cycle-length moments
(`unit_disk_corrected_normal`, `unit_disk_normal_diagnostics`), yielding ordered
phase endpoints (`unit_disk_bkt`, `unit_disk_corrected_normal`)

$$
\Theta \le T_-(\rho) \le T_+(\rho) \le \frac{4\pi \rho}{\log \rho - \log \log \rho + \log 4}.
$$

At every fixed $\rho \ge 1$ and $T > 0$, every $L^2$-normalized measurable
orbital (even box-dependent) has subextensive occupation at most
$D L^{2 - \alpha}$ ($\alpha > 0$), with the constant orbital attaining the
maximum (`unit_disk_no_condensation`, `unit_disk_maximal`).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies **121 comparison targets**
(32 in `BoseGas2D.Gas` and 89 in `Bulk`) checked by Lake Comparator.
[Challenge.lean](Challenge.lean) (979 physical lines, 91,433 bytes, within
Palomar's 1,000-line / 100 KiB specification cap) imports only `Mathlib` and
contains the repository's only 121 `by sorry` theorem slots.
[Solution.lean](Solution.lean) proves all 121 targets from
[`BoseGas2D/`](BoseGas2D/), [`Gas/`](Gas/), and [`Bulk/`](Bulk/) (2,896 modules
total, 0 unreachable modules) without importing `Challenge.lean`, contains zero
`sorry` placeholders, and depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Two-dimensional unit-disk theorems (`BoseGas2D.Gas`)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`unit_disk_gibbs`](Challenge.lean#L94) | Convergent positive Dyson kernel, positive real $Z_N(0)$, winding-variance identity for $f_s \in [0, 1]$, diagonal $\gamma(x,x) = N/L^2$, and $0 \le \gamma(x,y) \le N/L^2$ for $\rho \ge 1, L > 0, T > 0$. | [Solution](Solution.lean#L80) |
| [`unit_disk_bkt`](Challenge.lean#L106) | For any $\Theta > 0$ and large $\rho \ge \rho_0$, superfluid phase on $(0, \Theta]$, normal phase on $[64\pi\rho, \infty)$, and ordered endpoints $\Theta \le T_-(\rho) \le T_+(\rho) \le 64\pi\rho$. | [Solution](Solution.lean#L98) |
| [`unit_disk_isotropy`](Challenge.lean#L111) | Directional twist equals coordinate twist along $e_1$, $\mathrm{Im}\, Z_N(\theta z) = 0$, and directional curvature equals $\lVert z \rVert^2 f_s$ for all $z \in \mathbb{R}^2$. | [Solution](Solution.lean#L108) |
| [`unit_disk_diamagnetic`](Challenge.lean#L116) | Strict positivity $\mathrm{Re}\, Z_N(\theta z) > 0$ and diamagnetic free-energy bounds $0 \le F_N(\theta z) - F_N(0) \le (N/L^2) \lVert z \rVert^2 \theta^2$ for all twists. | [Solution](Solution.lean#L116) |
| [`unit_disk_rigidity`](Challenge.lean#L121) | Uniform quadratic twist lower bound $a \rho \lVert z \rVert^2 \theta^2 \le F_N(\theta z) - F_N(0)$ throughout the fundamental square $\lvert \theta z_i \rvert \le \pi$ for $0 < T \le \Theta$. | [Solution](Solution.lean#L125) |
| [`unit_disk_winding_gaussian`](Challenge.lean#L125) | Exact Gaussian upper comparison $\mathbb{P}(W = w) \le e^{-\lVert w \rVert^2 T L^2 / (4N)} \mathbb{P}(W = 0)$ at every $\rho \ge 1, L > 0, T > 0, N \ge 1$. | [Solution](Solution.lean#L135) |
| [`unit_disk_winding_points`](Challenge.lean#L128) | Uniform Gaussian upper bound and matching $c T/\rho$ lower bound on the central disk $\lVert w \rVert^2 \le \delta \rho / T$. | [Solution](Solution.lean#L142) |
| [`unit_disk_winding_window`](Challenge.lean#L133) | Pointwise Gaussian lower bound $c e^{-K s^2 / (\rho/T)} / (\rho/T)$ up to linear winding radius $s \le a \rho / T$. | [Solution](Solution.lean#L152) |
| [`unit_disk_boxes`](Challenge.lean#L139) | Single box threshold $L_0(\Theta)$ independent of $(\rho, T)$ giving $f_s \ge a$, two-sided power laws with $\rho$-prefactors, truncated quadratic rigidity, and boosted Gaussian winding bounds. | [Solution](Solution.lean#L163) |
| [`unit_disk_winding_boost`](Challenge.lean#L152) | Exact Galilean boost identity relating $\mathbb{P}(W = w + N u)$ to $\mathbb{P}(W = w)$ for all $w, u \in \mathbb{Z}^2$. | [Solution](Solution.lean#L187) |
| [`unit_disk_short_winding`](Challenge.lean#L156) | At every $\rho \ge 1, T > 0$, short cycles contribute at most $C e^{-c L}$ to nonzero-winding probability, giving $\mathbb{P}(\exists \text{ winding cycle} > \varepsilon L) \ge 1 - \mathbb{P}(W = 0) - C e^{-c L}$. | [Solution](Solution.lean#L195) |
| [`unit_disk_winding_cycles`](Challenge.lean#L159) | Probability at least $1 - C T / \rho \ge 1/2$ of a winding cycle of length exceeding $\varepsilon L$ throughout the low-temperature interval. | [Solution](Solution.lean#L201) |
| [`unit_disk_power_law`](Challenge.lean#L163) | Positive stiffness $f_s \ge a$ and two-sided power-law correlation bounds $d \rho (1 + R)^{-W/\rho} \le \gamma(x, x+z) \le C \rho (1 + R)^{-v T/\rho}$. | [Solution](Solution.lean#L209) |
| [`unit_disk_constant_orbital`](Challenge.lean#L170) | Submacroscopic occupation of the constant orbital throughout the low-temperature interval. | [Solution](Solution.lean#L221) |
| [`unit_disk_maximal`](Challenge.lean#L174) | The constant orbital $1/L$ is $L^2$-normalized and attains the maximum $\lvert \langle \psi, \gamma \psi \rangle \rvert \le \int_Q \gamma(0, y)\, dy$ over all normalized measurable $\psi$. | [Solution](Solution.lean#L230) |
| [`unit_disk_exponential_floor`](Challenge.lean#L179) | Pointwise exponential lower bound $\gamma(x, y) \ge c e^{-C R}$ for $L \ge 6$ at every fixed $\rho \ge 1, T > 0$. | [Solution](Solution.lean#L238) |
| [`unit_disk_winding_floor`](Challenge.lean#L182) | At every fixed $\rho \ge 1, T > 0$, nonzero-winding probability and $f_s$ decay at most exponentially in $L$. | [Solution](Solution.lean#L245) |
| [`unit_disk_cycle_exponential`](Challenge.lean#L187) | Simultaneous exponential lower bound $\mathbb{P}(\ell_{\mathrm{tag}} = k) \ge c e^{-C k}$ for every $1 \le k \le N$. | [Solution](Solution.lean#L254) |
| [`unit_disk_heat_floor`](Challenge.lean#L190) | Periodic-heat lower floor $b \thinspace G_L^{\mathrm{per}}(1/T, y - x) \le \gamma(x, y)$ and $b \le n_0$ at all positive temperatures. | [Solution](Solution.lean#L261) |
| [`unit_disk_normal_length`](Challenge.lean#L193) | Bounded strictly positive $n_0 \in [b, D]$ and bounded second-moment correlation length $\xi_2 \le D$ in the high-temperature normal criterion. | [Solution](Solution.lean#L268) |
| [`unit_disk_low_moments`](Challenge.lean#L196) | Divergence of 0th and 2nd spatial moments and correlation length $\xi_2 \ge c L^{1 - W/(4\rho)}$ throughout the low-temperature BKT interval. | [Solution](Solution.lean#L276) |
| [`unit_disk_normal_moments`](Challenge.lean#L200) | Uniform box-independent upper bounds on all spatial moments $M_k \le D_k$ in the normal regime. | [Solution](Solution.lean#L287) |
| [`unit_disk_all_temperatures`](Challenge.lean#L203) | Algebraic upper bound $\lvert \gamma(x, y) \rvert \le C (1 + R)^{-\nu}$ at every fixed $\rho \ge 1$ and $T > 0$. | [Solution](Solution.lean#L294) |
| [`unit_disk_no_condensation`](Challenge.lean#L206) | Uniform absence of BEC: every normalized measurable orbital $\psi$ has occupation at most $D L^{2 - \alpha}$ ($\alpha > 0$) at every fixed $\rho \ge 1, T > 0$. | [Solution](Solution.lean#L301) |
| [`unit_disk_normal`](Challenge.lean#L212) | Exponential decay of $f_s$ in $L$ and $\gamma$ in $R$ under the explicit high-temperature criterion $4\pi (1/T) R \rho e^{R\pi / T} < 1$. | [Solution](Solution.lean#L313) |
| [`unit_disk_log_normal`](Challenge.lean#L219) | Normal phase and upper endpoint bound $T_+(\rho) \le 4\pi \rho / (\log \rho - 2 \log \log \rho - 4)$ for $\rho \ge e^{10}$. | [Solution](Solution.lean#L326) |
| [`unit_disk_corrected_normal`](Challenge.lean#L223) | Sharpened normal-phase bound $T_+(\rho) \le 4\pi \rho / (\log \rho - \log \log \rho + \log 4)$ for $\rho \ge e^{32}$. | [Solution](Solution.lean#L334) |
| [`unit_disk_normal_diagnostics`](Challenge.lean#L226) | Above the sharpened normal threshold ($\rho \ge e^{32}$), all spatial moments, $\xi_2$, $\mathbb{E}[e^{c \ell_{\mathrm{tag}}}]$, and longest-cycle tails are uniformly controlled. | [Solution](Solution.lean#L342) |
| [`unit_disk_upper_scale`](Challenge.lean#L233) | Asymptotic upper scaling $T_+(\rho) \le (4\pi + \varepsilon) \rho / \log \rho$ for all sufficiently large $\rho$. | [Solution](Solution.lean#L354) |
| [`unit_disk_every_length`](Challenge.lean#L235) | Explicit closed-form lower bound on $\mathbb{P}(\ell_{\mathrm{tag}} = k)$ for every $1 \le k \le N$, $L \ge 1$, $\rho \ge 1$, $T > 0$. | [Solution](Solution.lean#L360) |
| [`unit_disk_long_cycles`](Challenge.lean#L241) | Truncated mean tagged cycle length grows at least as $c \sqrt{1 + \log R}$ for $1 \le R \le L$ in the low-temperature phase. | [Solution](Solution.lean#L369) |
| [`unit_disk_normal_cycles`](Challenge.lean#L244) | Explicit exponential moment $\mathbb{E}[e^{\ell_{\mathrm{tag}}/(2T)}] \le C$ and longest-cycle tail above the logarithmic normal threshold ($\rho \ge e^{10}$). | [Solution](Solution.lean#L378) |

### Three-dimensional theorems (`Bulk`)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`bulk_directional`](Challenge.lean#L396) | Positive $Z_N(0)$, real directional $Z_N(\theta z)$, diamagnetic bounds $0 \le F_N(\theta z) - F_N(0) \le (N/L^2)\lVert z \rVert^2 \theta^2$, and $f_s(z) = (L^2 T / (2N)) \mathbb{E}_N[(z \cdot W)^2] \in [0, \lVert z \rVert^2]$. | [Solution](Solution.lean#L393) |
| [`bulk_rigidity`](Challenge.lean#L403) | Quadratic directional twist rigidity throughout the fundamental cube for dilated profiles $w / \rho$ with $0$ in essential support. | [Solution](Solution.lean#L406) |
| [`bulk_diagonal`](Challenge.lean#L408) | Exact diagonal one-body density $\gamma(x, x) = (n + 1) / L^3$ for every repulsive potential. | [Solution](Solution.lean#L417) |
| [`bulk_maximal`](Challenge.lean#L410) | The constant orbital $L^{-3/2}$ is $L^2$-normalized and maximizes $\lvert \langle \psi, \gamma \psi \rangle \rvert \le n_0$ over all normalized measurable $\psi$. | [Solution](Solution.lean#L421) |
| [`bulk_simultaneous`](Challenge.lean#L415) | Simultaneous stiffness, pointwise ODLRO, BEC, and macroscopic cycles (`orderBounds`) for dilated unit-range profiles $w / \rho$ with $0$ in essential support. | [Solution](Solution.lean#L428) |
| [`caps_nonradial`](Challenge.lean#L421) | Explicit witness that the clipped ball $\lVert x \rVert \le 1, \lvert x_0 \rvert \le 9/10$ is non-radial. | [Solution](Solution.lean#L439) |
| [`caps_simultaneous`](Challenge.lean#L422) | Simultaneous `orderBounds` for the explicit non-radial clipped-ball potential. | [Solution](Solution.lean#L443) |
| [`bulk_short_range`](Challenge.lean#L426) | Simultaneous `orderBounds` and `twistBounds` for unit-bounded, unit-range profiles supported in an existential ball around the origin. | [Solution](Solution.lean#L451) |
| [`bulk_arbitrary`](Challenge.lean#L432) | Simultaneous `orderBounds` and `twistBounds` for arbitrary bounded even finite-range profiles $w$ with $I > 0$ at small coupling $g w / \rho$ (may vanish near $0$). | [Solution](Solution.lean#L463) |
| [`bulk_winding_gaussian`](Challenge.lean#L438) | Exact 3D Gaussian upper comparison $\mathbb{P}(W = w) \le e^{-\lVert w \rVert^2 T L^2 / (4N)} \mathbb{P}(W = 0)$. | [Solution](Solution.lean#L473) |
| [`bulk_winding_cycles`](Challenge.lean#L441) | Central Gaussian winding bounds and joint macroscopic-cycle / $\Omega(\sqrt{\rho L / T})$-winding event for dilated $g w / \rho$. | [Solution](Solution.lean#L479) |
| [`bulk_sector_events`](Challenge.lean#L452) | Macroscopic cycle bounds conditional on any winding set $E$ of mass $\ge C / L^3$ for dilated $g w / \rho$. | [Solution](Solution.lean#L496) |
| [`bulk_pinned_cycles`](Challenge.lean#L457) | Pointwise winding mass and macroscopic cycles at each central winding vector $\lVert m \rVert^2 \le h \rho L / T$ (including $0$) for $g w / \rho$. | [Solution](Solution.lean#L506) |
| [`bulk_partition_increment`](Challenge.lean#L465) | One-sided control $Z_{n+1}/Z_{n+2} \le Z_n/Z_{n+1} + C/L^3$ on adjacent partition-function ratios for fixed $v, d, T$. | [Solution](Solution.lean#L517) |
| [`bulk_fixed_chemical`](Challenge.lean#L469) | One-particle canonical chemical potential satisfies $a d \le F_{N} - F_{N-1} \le C d$ for fixed $v$ ($I > 0$) and $0 < T \le A d$. | [Solution](Solution.lean#L524) |
| [`bulk_fixed_cost`](Challenge.lean#L475) | Mesoscopic-to-extensive particle removal cost $a d i \le F_n - F_{n-i} \le C d i$ for fixed $v$ and $0 < T \le A d$. | [Solution](Solution.lean#L534) |
| [`bulk_fixed_energy`](Challenge.lean#L481) | Canonical free-energy scaling $a d^2 L^3 \le F_n(0) \le C d^2 L^3$ for fixed $v$ and $0 < T \le A d$. | [Solution](Solution.lean#L545) |
| [`bulk_fixed_order`](Challenge.lean#L486) | Fixed-potential stiffness, twist rigidity, pointwise ODLRO $\gamma \ge c d$, and BEC $n_0 \ge (c/2) N$ at scale $a \sqrt{d}$. | [Solution](Solution.lean#L555) |
| [`bulk_fixed_simultaneous`](Challenge.lean#L493) | Simultaneous `orderBounds` and `twistBounds` for fixed $v$ at $0 < T \le A d$ with $\sqrt{d}$-scaled cycle constant. | [Solution](Solution.lean#L569) |
| [`bulk_fixed_exchange`](Challenge.lean#L497) | Upgrades macroscopic cycle lower bound $u$ to a density-independent constant for fixed $v$ at $0 < T \le A d$. | [Solution](Solution.lean#L579) |
| [`bulk_fixed_boxes`](Challenge.lean#L501) | Single scaled box threshold $L \sqrt{I d} \ge K(H)$ yielding density-independent `orderBounds` ($f_s(z) \ge (a/2)\lVert z \rVert^2$, ODLRO, BEC, cycles) and truncated quadratic rigidity. | [Solution](Solution.lean#L589) |
| [`bulk_fixed_uniform`](Challenge.lean#L507) | Density-independent `orderBounds` and full fundamental-cube quadratic `twistBounds` for fixed $v$ at $0 < T \le A d$. | [Solution](Solution.lean#L603) |
| [`bulk_fixed_winding`](Challenge.lean#L511) | Central Gaussian winding bounds and joint macroscopic-cycle / large-winding event for fixed $v$ at $0 < T \le A \rho$. | [Solution](Solution.lean#L613) |
| [`bulk_fixed_events`](Challenge.lean#L520) | Macroscopic cycles conditional on any winding set $E$ of mass $\ge C / (\sqrt{d} L)^3$ for fixed $v$. | [Solution](Solution.lean#L629) |
| [`bulk_fixed_pinned`](Challenge.lean#L524) | Pointwise winding mass and macroscopic cycles at each central winding vector $\lVert w \rVert^2 \le h d L / T$ (including $0$) for fixed $v$. | [Solution](Solution.lean#L639) |
| [`bulk_fixed_points`](Challenge.lean#L530) | Pointwise winding lower bound extending to linear scale $\lvert w_i \rvert \le a \sqrt{I d} L$. | [Solution](Solution.lean#L650) |
| [`bulk_fixed_log`](Challenge.lean#L536) | Macroscopic cycles pinned at each winding with $\lVert w \rVert^2 \le a X \log X$ ($X = \sqrt{I d} L$). | [Solution](Solution.lean#L662) |
| [`bulk_fixed_rare`](Challenge.lean#L541) | Macroscopic cycles on rare winding events $E$ down to stretched-exponential mass $2 \exp(-C X^{23/22})$. | [Solution](Solution.lean#L673) |
| [`bulk_fixed_linear`](Challenge.lean#L546) | Macroscopic cycles pinned at every winding point up to linear scale $\lvert w_i \rvert \le a \sqrt{I d} L$. | [Solution](Solution.lean#L685) |
| [`bulk_cycles_rare`](Challenge.lean#L551) | Simultaneous existence of any fixed number $r \ge 1$ of distinct macroscopic cycles on rare events down to mass $2 \exp(-C X^{23/22})$. | [Solution](Solution.lean#L696) |
| [`bulk_cycles_linear`](Challenge.lean#L556) | Simultaneous $r \ge 1$ distinct macroscopic cycles pinned at every winding point up to linear scale $\lvert w_i \rvert \le a \sqrt{I d} L$. | [Solution](Solution.lean#L710) |
| [`bulk_fixed_gaussian`](Challenge.lean#L561) | Uniform Gaussian pointwise lower bound $c e^{-C r^2 / B} / B^{3/2}$ up to $\lvert w_i \rvert \le a B$ ($B = d L / T$). | [Solution](Solution.lean#L723) |
| [`bulk_accessible_cycles`](Challenge.lean#L567) | Positive mass, macroscopic tagged/pair cycles, and $r$ distinct macroscopic cycles on any winding set $E$ containing a point with $\lvert w_i \rvert \le a d L / T$. | [Solution](Solution.lean#L735) |
| [`bulk_winding_boost`](Challenge.lean#L573) | Exact 3D Galilean boost identity relating any permutation observable on sector $\{w + N b\}$ to sector $\{w\}$. | [Solution](Solution.lean#L749) |
| [`bulk_cycle_speed`](Challenge.lean#L578) | Exponentially small probability $\le e^{-A L}$ that any cycle has winding speed exceeding $q$ per step. | [Solution](Solution.lean#L756) |
| [`bulk_winding_mass`](Challenge.lean#L581) | With probability $\ge 1 - \varepsilon$, all winding cycles have length $\ge L/q$ and carry total particle mass $> a L \sqrt{d L / T} / q$. | [Solution](Solution.lean#L761) |
| [`bulk_boosted_cycles`](Challenge.lean#L585) | In Galilean-boosted sectors $w + N b$ ($b \ne 0$), $r$ distinct macroscopic cycles and all cycles simultaneously wind with exponentially small failure probability. | [Solution](Solution.lean#L768) |
| [`bulk_normal`](Challenge.lean#L594) | Exponential decay of $f_s$ in $L$ and $\gamma$ in $R$ under the explicit high-temperature insertion criterion $\mathrm{insertionCost} < 1$. | [Solution](Solution.lean#L784) |
| [`bulk_dilute`](Challenge.lean#L600) | Dilute normal phase above $(1 + \varepsilon) T_{\mathrm{id}}(\rho)$ with exponential decay of $f_s$ and $\gamma$. | [Solution](Solution.lean#L796) |
| [`bulk_uniform_normal`](Challenge.lean#L607) | Uniform normal bounds (`normalBounds`: stiffness, winding, twist, correlations, all spatial moments, exponential tagged moment, $P_2$, longest cycle) above $(1 + \varepsilon) T_{\mathrm{id}}(\rho)$ for small $\rho I^3$ (including $I = 0$). | [Solution](Solution.lean#L808) |
| [`bulk_two_phases`](Challenge.lean#L611) | Complete two-phase theorem (`orderBounds`, `twistBounds` below $\Theta$ and `normalBounds` above $`(1 + \varepsilon) T_{\mathrm{id}}(\rho)`$) for high-density dilated $g w / \rho$. | [Solution](Solution.lean#L817) |
| [`bulk_pair_identity`](Challenge.lean#L618) | Exact identity $P_2 = \mathbb{E}[\ell_{\mathrm{tag}} - 1] / n$ for all repulsive $v$, $L > 0$, $T > 0$, $n \in \mathbb{N}$. | [Solution](Solution.lean#L833) |
| [`bulk_normal_cycles`](Challenge.lean#L620) | Exponential moment $\mathbb{E}[e^{c \ell_{\mathrm{tag}}}] \le C$, $P_2 \le C / (c n)$, and longest-cycle tail above $(1 + \varepsilon) T_{\mathrm{id}}(\rho)$. | [Solution](Solution.lean#L837) |
| [`bulk_activity`](Challenge.lean#L626) | At fixed thermal density $x > 0$ (including $x = x_c$) as $\sqrt{T} L \to \infty$ and $\hat{d} I^3 \to 0$, $Z_{N-1}/Z_N \to z$, $\log(Z_{N-1}/Z_N) \to \log z$, and finite-length tagged fractions converge to $(4\pi j)^{-3/2} z^j / x$. | [Solution](Solution.lean#L848) |
| [`bulk_cycle_tail`](Challenge.lean#L634) | In the fixed-thermal-density limit followed by $B \to \infty$, $\mathbb{P}(\ell_{\mathrm{tag}} > B) \to 1 - \min(x, x_c) / x$. | [Solution](Solution.lean#L861) |
| [`bulk_cycle_concentration`](Challenge.lean#L638) | Exponential concentration $\le e^{-c N}$ for the empirical proportions of any fixed finite list of cycle lengths at fixed thermal density $x > 0$. | [Solution](Solution.lean#L869) |
| [`bulk_pair_upper`](Challenge.lean#L646) | Uniform upper bound $P_2 \le 1/2 + \varepsilon$ as $T / D^2 \to 0$, $D I \to 0$, $D L \to \infty$ (including $I = 0$). | [Solution](Solution.lean#L882) |
| [`bulk_fixed_pair_upper`](Challenge.lean#L649) | Fixed-potential upper bound $P_2 \le 1/2 + \varepsilon$ for $0 < T \le A d$, small $d$, and large $d L^3$. | [Solution](Solution.lean#L889) |
| [`bulk_cycle_convex`](Challenge.lean#L652) | General upper bound $\mathbb{E}[f(\ell_{\mathrm{tag}}/N)] \le \int_0^1 f(t)\, dt + \varepsilon$ for $1$-Lipschitz nondecreasing $f$ with $t f(t)$ convex. | [Solution](Solution.lean#L896) |
| [`bulk_cycle_moments`](Challenge.lean#L657) | Cold-dilute moment upper bounds $\mathbb{E}[(\ell_{\mathrm{tag}}/N)^k] \le 1 / (k + 1) + \varepsilon$ for every $k \ge 1$. | [Solution](Solution.lean#L906) |
| [`bulk_cycle_excess`](Challenge.lean#L661) | Cold-dilute excess upper bound $\mathbb{E}[(\ell_{\mathrm{tag}}/N - z)_+] \le (1 - z)^2 / 2 + \varepsilon$ uniformly for $z \in [0, 1]$. | [Solution](Solution.lean#L913) |
| [`bulk_uniform_pressure`](Challenge.lean#L665) | Uniform pressure comparison $\lvert \log(Z_{v,n}/Z_{w,n}) - \log(Z_{v,m}/Z_{w,m}) \rvert \le \varepsilon (n - m)$ for any two repulsive potentials with small $\sqrt{T} I$. | [Solution](Solution.lean#L921) |
| [`bulk_cycle_envelope`](Challenge.lean#L671) | All-temperature uniform upper bound $\mathbb{E}[f(\ell_{\mathrm{tag}}/N)] \le \int_0^r f(t)\, dt + \varepsilon$ with ideal excess fraction $r = (1 - x_c T^{3/2} / \hat{d})_+$ (including $I = 0$). | [Solution](Solution.lean#L930) |
| [`bulk_moment_envelope`](Challenge.lean#L677) | All-temperature uniform moment envelope $\mathbb{E}[(\ell_{\mathrm{tag}}/N)^k] \le r^{k+1}/(k + 1) + \varepsilon$. | [Solution](Solution.lean#L941) |
| [`bulk_excess_envelope`](Challenge.lean#L682) | All-temperature uniform excess envelope $`\mathbb{E}[(\ell_{\mathrm{tag}}/N - z)_+] \le (r - z)_+^2 / 2 + \varepsilon`$. | [Solution](Solution.lean#L949) |
| [`bulk_pair_envelope`](Challenge.lean#L686) | All-temperature uniform pair envelope $P_2 \le r^2 / 2 + \varepsilon$ for small $\hat{d} I^3$ and large $N$. | [Solution](Solution.lean#L958) |
| [`bulk_fixed_pair_limit`](Challenge.lean#L690) | Exact convergence $\lvert P_2 - 1/2 \rvert \le \varepsilon$ as $d \downarrow 0, L \sqrt{I d} \to \infty$ uniformly for $0 < T \le A d$. | [Solution](Solution.lean#L966) |
| [`bulk_fixed_tag_limit`](Challenge.lean#L694) | Uniform convergence $\lvert \mathbb{P}(\ell_{\mathrm{tag}}/N > z) - (1 - z) \rvert \le \varepsilon$ over all $z \in [0, 1]$ as $d \downarrow 0, L \sqrt{I d} \to \infty$. | [Solution](Solution.lean#L974) |
| [`bulk_fixed_ewens`](Challenge.lean#L698) | Total-variation convergence of the cycle partition of $k$ independent uniform labels (with replacement) to the Ewens(1) uniform-permutation law. | [Solution](Solution.lean#L983) |
| [`bulk_fixed_poisson_dirichlet`](Challenge.lean#L711) | Almost sure unit mass of GEM(1) stick-breaking and $\ell^1$ bounded-Lipschitz convergence of all ranked cycle fractions to $\mathrm{PD}(1)$. | [Solution](Solution.lean#L994) |
| [`bulk_fixed_joint_ranks`](Challenge.lean#L717) | Joint convergence and asymptotic independence of ranked cycle fractions from total winding $W$, uniform over $W$-dependent $1$-Lipschitz tests. | [Solution](Solution.lean#L1006) |
| [`bulk_fixed_response_cycles`](Challenge.lean#L724) | Stiffness-weighted cycle law (biased by $(z \cdot W)^2$) converges to $\mathrm{PD}(1)$ uniformly over all unit directions $z$. | [Solution](Solution.lean#L1017) |
| [`bulk_fixed_pinned_pair_limit`](Challenge.lean#L731) | Pointwise conditional pair limit $P_2(\cdot \mid W = w) \to 1/2$ for every $\lvert w_i \rvert \le H \sqrt{d L / T}$ (including $w = 0$) at fixed $(d, T)$ and large $L$. | [Solution](Solution.lean#L1030) |
| [`bulk_fixed_pinned_ranks`](Challenge.lean#L737) | Pointwise conditional $\mathrm{PD}(1)$ rank limit given $W = w$ for every $\lvert w_i \rvert \le H \sqrt{d L / T}$ (including $w = 0$) at fixed $(d, T)$ and large $L$. | [Solution](Solution.lean#L1040) |
| [`bulk_thermal_chemical`](Challenge.lean#L745) | All-temperature thermodynamic upper bound $T \log(Z_n / Z_{n+1}) \le T \log z_{\mathrm{id}}(d, T) + 2 d I + \varepsilon$ (including $I = 0$). | [Solution](Solution.lean#L1052) |
| [`bulk_local_short_cycles`](Challenge.lean#L750) | Exponential tail for short-cycle counts (length $\le B$ up to a logarithmic factor beyond $`T / (d I)`$) weighted by any periodic $0 \le f \le 1$, keeping leading thermal density $x_c T^{3/2}$. | [Solution](Solution.lean#L1060) |
| [`bulk_short_cycles`](Challenge.lean#L761) | Global exponential tail for total particle count on cycles of length $\le B$ exceeding $(x_c T^{3/2} + \varepsilon d) L^3$. | [Solution](Solution.lean#L1075) |
| [`bulk_occupation_source`](Challenge.lean#L768) | Exact finite-volume exponential source bound $e^{s n_0} Z_v(N) \le \sum_{k=0}^N e^{s k} Z_0(N - k)$ for all $s \ge 0$ and repulsive $v$. | [Solution](Solution.lean#L1085) |
| [`bulk_occupation_envelope`](Challenge.lean#L771) | All-temperature uniform condensate upper bound $n_0 / N \le r + \varepsilon$ (including at critical density and $I = 0$). | [Solution](Solution.lean#L1091) |
| [`bulk_chain_loss`](Challenge.lean#L776) | Repulsion loss on open $2j$-step chains bounding $Z_{n+2j+1} \gamma_{n+2j}(x, y)$ by short-return heat sums plus $e^{-a \sqrt{T} j} Z_{n+1} (n+1)/L^3$. | [Solution](Solution.lean#L1098) |
| [`bulk_excess_chemical`](Challenge.lean#L782) | Positive canonical chemical potential lower bound $T \log(Z_n / Z_{n+1}) \ge a T^{3/2}$ throughout the excess-density regime $x_c T^{3/2} \le (1 - \varepsilon) d$. | [Solution](Solution.lean#L1106) |
| [`bulk_density_return`](Challenge.lean#L788) | Bridge-density return inequality incorporating repulsion around removed particles to bound $(1 + b) Z_{n+k+1} (n+k+1)/L^3$. | [Solution](Solution.lean#L1116) |
| [`bulk_uniform_chemical`](Challenge.lean#L795) | Two-sided canonical chemical potential $a \rho \le T \log(Z_n / Z_{n+1}) \le (2 I + \eta) \rho$ uniformly across the dilute excess-density region $x_c T^{3/2} \le (1 - \varepsilon) d$. | [Solution](Solution.lean#L1125) |
| [`bulk_local_density`](Challenge.lean#L802) | Exponential upper moment for local particle counts in unions of balls of radius $s \ge A / \sqrt{d}$ (arbitrary finite center measure $\nu$) when $b d \le \min(1, T)$ and $x_c T^{3/2} \le d$. | [Solution](Solution.lean#L1137) |
| [`bulk_local_lower`](Challenge.lean#L813) | Exponential lower-tail moment for particle shortage in $m$ disjoint balls of radius $B / \sqrt{d}$ when $b d \le T$ and $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1152) |
| [`bulk_local_packing`](Challenge.lean#L822) | Exponential moment bound for the minimal number of particles deleted to enforce pairwise spacing $b$ ($d b^3 \le \delta$) in $m$ separated $2R$-balls. | [Solution](Solution.lean#L1165) |
| [`bulk_local_long_packing`](Challenge.lean#L838) | Exponentially small shortage probability for selecting $\ge m u / \sqrt{d}$ pairwise $b$-separated particles on cycles longer than $k$ in $m$ balls when $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1183) |
| [`bulk_local_segments`](Challenge.lean#L852) | Exponentially small failure probability for selecting $\ge x m / \sqrt{d}$ cycle segments of length $k$ with both ends $b$-separated, end-to-end distance $< s/\sqrt{d}$, and disjoint subcollection $\ge 1/(2k+1)$. | [Solution](Solution.lean#L1202) |
| [`bulk_confined_segments`](Challenge.lean#L868) | Multi-slice extension confining all $k+1$ legs of every selected segment within $s/\sqrt{d}$ of its initial point at all $j+1$ equal time slices, uniformly in $j$. | [Solution](Solution.lean#L1224) |
| [`bulk_thermal_cycles`](Challenge.lean#L885) | Macroscopic cycles at $\eta \sqrt{d}$ scale throughout $0 < T, T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1249) |
| [`bulk_uniform_thermal_cycles`](Challenge.lean#L891) | Density- and temperature-uniform macroscopic cycle lower bounds ($P_2 \ge \eta^2 / 2$, $\mathbb{P}(\ell_{\mathrm{tag}} \ge \eta N) \ge \eta$, $\mathbb{P}(\ell_{\max} \ge \eta N) \ge \eta$) throughout $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1259) |
| [`bulk_thermal_stiffness`](Challenge.lean#L896) | Directional twist rigidity `twistBounds` with coefficient $C T / \sqrt{d}$ throughout $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1268) |
| [`bulk_thermal_condensation`](Challenge.lean#L900) | Density- and temperature-uniform BEC lower bound $n_0 \ge \eta N$ throughout $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1274) |
| [`bulk_uniform_thermal_stiffness`](Challenge.lean#L904) | Simultaneous density- and temperature-uniform positive bounds for $f_s(z)$, quadratic `twistBounds`, BEC $n_0 / N \ge b$, $P_2 \ge \eta^2/2$, and macroscopic tagged/longest cycles throughout $T^{3/2} \le \theta d$. | [Solution](Solution.lean#L1280) |
| [`bulk_critical_packing`](Challenge.lean#L924) | Extends the exponential close-pair packing-loss bound all the way up to the ideal critical density $x_c T^{3/2} \le d$. | [Solution](Solution.lean#L1293) |
| [`bulk_near_ideal_long_packing`](Challenge.lean#L940) | Exponentially small shortage probability for $\ge m u / \sqrt{d}$ pairwise $b$-separated time-zero particles on cycles longer than $k$ throughout $\theta d \le T^{3/2}$ and $T \le (1 - \varepsilon) T_{\mathrm{id}}(d)$. | [Solution](Solution.lean#L1311) |
| [`bulk_near_ideal_stiffness`](Challenge.lean#L957) | Uniform positive directional superfluid response $`c \rho \lVert z \rVert^2 \le \mathbb{E}_N[(z \cdot W)^2]/(\beta L) = 2(N/L^3)f_s(z) \le 2(N/L^3)\lVert z \rVert^2`$, $f_s(z) \ge c \lVert z \rVert^2$, and `twistBounds` up to $`(1 - \varepsilon) T_{\mathrm{id}}(\rho)`$. | [Solution](Solution.lean#L1330) |
| [`bulk_helicity_envelopes`](Challenge.lean#L965) | Thermodynamic envelopes satisfy $0 \le Y_- \le Y_+ \le 2\rho$, with $Y_- \ge c \rho$ for $T \le (1 - \varepsilon) T_{\mathrm{id}}(\rho)$ and $Y_- = Y_+ = 0$ for $T \ge (1 + \varepsilon) T_{\mathrm{id}}(\rho)$ at small $\rho$. | [Solution](Solution.lean#L1340) |
| [`bulk_dilute_boundaries`](Challenge.lean#L971) | Nonemptiness, boundedness, ordering $(1 - \varepsilon) T_{\mathrm{id}}(\rho) \le T_-(\rho) \le T_+(\rho) \le (1 + \varepsilon) T_{\mathrm{id}}(\rho)$, and $\lim_{\rho \downarrow 0} T_\pm(\rho) / T_{\mathrm{id}}(\rho) = 1$. | [Solution](Solution.lean#L1348) |

## Reading the specification

All 121 theorems are formulated directly in terms of periodic Gaussian heat
kernels, Dyson series, and Lebesgue integrals on $[0, L)^D$, with no external
statistical-mechanics axioms.

| Component | Meaning |
| --- | --- |
| [2D torus, Dyson kernel, and unit-disk observables](Challenge.lean#L20) | `Plane`, `period`, `cell`, `torusNorm`, `heat`, `energy`, `freeKernel`, `dyson`, `boundedKernel`, `planeKernel`, `gibbsKernel`, `partitionFunction`, `densityMatrix`, `superfluidFraction`, `IsSuperfluidPhase`, `IsNormalPhase`, `lowerEndpoint`, `upperEndpoint`, `disk`, `liftTrace`, `windingMass`, `spatialMoment`, `correlationLength`, `occupation`, `orbit`, `boseMean`, `tagMean`, `projected`, `twistedZ`, `windProb`, `windCycleProb`, `axisProbability`, and `periodicHeat`. |
| [3D torus, repulsive potentials, and stiffness](Challenge.lean#L253) | `Space`, `pairValue`, `energy`, `planeKernel`, `gibbsKernel`, `partitionFunction`, `densityMatrix`, `superfluidFraction`, `IsRepulsive`, `spatialMoment`, `occupation`, `liftTrace`, `boseMean`, `tagMean`, `pairProbability`, `strength`, `insertionCost`, `vacuum`, `critical`, `idealTemperature`, `clipped`, `clippedCore`, `projected`, `twistedZ`, and `stiffness`. |
| [3D phase predicates, winding sectors, and boosted events](Challenge.lean#L322) | `orderBounds`, `twistBounds`, `normalBounds`, `windProb`, `sectorMean`, `sectorCycles`, `sectorRanks`, `Winding.Event`, `Winding.prob`, `Winding.slice`, `Lap.running`, `Lap.moving`, `Lap.carriers`, `Lap.several`, and `Lap.together`. |
| [Ranked cycle fractions and GEM(1) / PD(1) law](Challenge.lean#L704) | `sortedFractions`, `cycleFractions`, `stickFractions`, and `stickLaw` (`Measure.infinitePi` on $[0, 1]^\mathbb{N}$). |
| [Thermodynamic filter and response boundaries](Challenge.lean#L912) | `thermodynamic`, `helicityValues`, `lowerHelicity`, `upperHelicity`, `lowerBoundary`, and `upperBoundary`. |

## How the proof works

The formal proof spans 2,896 modules (`Solution.lean`, 324 modules in
[`BoseGas2D/`](BoseGas2D/), 207 modules in [`Gas/`](Gas/), and 2,364 modules in
[`Bulk/`](Bulk/)), structured into five main stages:

1. **Two-dimensional high-density unit-disk BKT phase, normal threshold, and absence of BEC.**
   Adapting the planar dependent-mask and multiscale charge-repair machinery of
   `BoseGas2D/Planar/` to the fixed high-density unit-disk potential
   $`v_\rho(r) = \rho^{-1} \mathbf{1}_{r \le 1}`$ yields local density control,
   short-time binary routing choices proportional to $\rho$, additive
   conditional winding variances, and open-endpoint overlap comparisons with
   linear $\rho$ prefactors and $1/\rho$ scaled power-law exponents
   (`unit_disk_boxes`, `unit_disk_rigidity`). Inserting closed cycles of length
   $k$ controls partition-function ratios $`Z_{N-j}/Z_N`$ and sharpens the normal
   threshold to $4\pi \rho / (\log \rho - \log \log \rho + \log 4)$
   (`unit_disk_corrected_normal`), ordering $T_-(\rho) \le T_+(\rho)$.
   Separately, an all-temperature algebraic correlation upper bound combined
   with a Schur-test row-integral estimate proves subextensive occupation
   $\le D L^{2-\alpha}$ for every $L^2$-normalized measurable orbital
   (`unit_disk_no_condensation`, `unit_disk_maximal`).
2. **Three-dimensional dilated and cold-dilute order, chemical potential, and winding sectors.**
   Replacing planar currents by intersecting families of three-dimensional
   cubical currents and eliminating radiality via local translations and
   spatial-thermal dilation establishes simultaneous stiffness, pointwise
   ODLRO, BEC, and macroscopic cycles for arbitrary bounded even finite-range
   potentials with $I > 0$ (`bulk_arbitrary`). In the fixed-potential cold
   regime $0 < T \le A d$, rescaling by $b = \sqrt{I d}$ maps the interaction
   to integral $1/\rho'$ and replaces the $t^{-3/2}$ contact singularity on
   separated bridges by an integrable $t^{-1/2}$ bound, giving density-uniform
   `orderBounds`, `twistBounds`, chemical-potential scaling of order $d$, and
   Gaussian/linear/boosted winding-sector estimates (`bulk_fixed_boxes`,
   `bulk_fixed_uniform`, `bulk_boosted_cycles`).
3. **Thermal-scale simultaneous stiffness, BEC, and macroscopic cycles ($T^{3/2} \le \theta d$).**
   Across the thermal regime $b d \le T$, $T^{3/2} \le \theta d$, exponential
   upper and lower local-density moments, close-pair packing-loss estimates,
   and multi-slice confined segment selections supply well-separated physical
   permutation segments (`bulk_confined_segments`). Positive integral
   expansions resample endpoint matchings to yield: (i) density-uniform
   macroscopic cycles via marked-pair diagonal subtraction (`bulk_uniform_thermal_cycles`);
   (ii) uniform BEC via cut-endpoint volume integration (`bulk_thermal_condensation`);
   and (iii) density- and temperature-uniform stiffness by scaling the number
   of path groups per site as $f = \lfloor \kappa \sqrt{d} / T \rfloor$ and
   screening inter-path contact fees (`bulk_uniform_thermal_stiffness`).
4. **Superfluid stiffness up to $(1 - \varepsilon) T_{\mathrm{id}}(\rho)$ and convergence of $T_\pm(\rho) / T_{\mathrm{id}}(\rho) \to 1$.**
   Between $\theta \rho \le T^{3/2}$ and $T \le (1 - \varepsilon) T_{\mathrm{id}}(\rho)$,
   global short-cycle tails (`bulk_short_cycles`) guarantee a positive supply
   of long-cycle labels. Comparing open-chain removal against closed-cycle
   insertion on finite time grids using a common short-loop contact functional
   $B(X) = \int (1 - e^{-V(X, \omega)})\, d\nu_q(\omega)$ forces the weighted
   open-chain row integral $S$ above $P e^{-k x_N}$ (`Bulk/NearIdealPacking.lean`).
   Confining $h \approx \beta^{1/8}$ chains in a ball, bounding seam repulsion,
   and extracting fixed particle number $N$ via a piecewise-linear tilted
   ensemble yields exponentially rare shortages of $b$-separated time-zero
   labels on long physical cycles (`bulk_near_ideal_long_packing`). Feeding
   these into the many-path contact-screened twist argument proves
   `bulk_near_ideal_stiffness`; combining with `bulk_uniform_normal` above
   $(1 + \varepsilon) T_{\mathrm{id}}(\rho)$ squeezes both thermodynamic
   response boundaries to $T_{\mathrm{id}}(\rho)$ (`bulk_dilute_boundaries`).
5. **All-temperature upper envelopes and Poisson–Dirichlet $\mathrm{PD}(1)$ exchange-cycle limits.**
   Midpoint coordinate exchange with auxiliary cells and transposition toggling
   yields the upper bound $P_2 \le 1/2 + o(1)$ and convex/moment upper bounds;
   uniform pressure comparison against the ideal gas lifts these to the
   all-temperature excess-fraction envelopes $P_2 \le r^2 / 2 + o(1)$ and
   $n_0 / N \le r + o(1)$ (`bulk_pair_envelope`, `bulk_occupation_envelope`).
   In the cold dilute regime $0 < T \le A d$, a positive-semidefinite directed
   routing comparison on marked grids proves the matching lower bound
   $P_2 \to 1/2$, uniform tagged cycle length, Ewens(1) $k$-sample partitions,
   $\ell^1$ bounded-Lipschitz convergence of all ranked cycle fractions to
   $\mathrm{PD}(1)$, asymptotic independence from $W$, invariance under
   $(z \cdot W)^2$ stiffness reweighting, and pointwise conditional limits at
   every central winding point including $w = 0$ (`bulk_fixed_poisson_dirichlet`,
   `bulk_fixed_joint_ranks`, `bulk_fixed_response_cycles`, `bulk_fixed_pinned_ranks`).

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical overview
and [docs/Modules.md](docs/Modules.md) for the full module architecture and
upstream provenance.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Operator-theoretic identification:** all canonical traces and density
  matrices are defined from the periodic Bose-symmetrized Dyson heat kernel;
  identification with the heat trace of a separately constructed unbounded
  self-adjoint Hamiltonian on $L^2(Q^N)$ is not formalized here.
* **Near-ideal condensation/cycles and leading $T_c$ shift:** the uniform lower
  bound up to $(1 - \varepsilon) T_{\mathrm{id}}(\rho)$ is proved for
  directional superfluid stiffness and twist rigidity; extending simultaneous
  BEC and macroscopic cycle lower bounds to $(1 - \varepsilon) T_{\mathrm{id}}$,
  proving $T_-(\rho) = T_+(\rho)$ at fixed $\rho$, proving $P_2 = r^2 / 2 + o(1)$
  or $r \cdot \mathrm{PD}(1)$ at intermediate temperatures, and establishing
  the leading interaction shift $\Delta T_c / T_{\mathrm{id}} \sim c a \rho^{1/3}$
  remain open.
* **2D transition sharpness:** equality $T_-(\rho) = T_+(\rho)$, the universal
  Nelson–Kosterlitz jump $2/\pi$, temperature monotonicity, and explicit
  numerical density thresholds $\rho_0$ in 2D are outside this repository.

Background references consulted for context (no external theorem is assumed as
a logical axiom):

* **R. P. Feynman (1953)**, *Atomic Theory of the λ Transition in
  Helium*, Phys. Rev. **91**, 1291–1301
  ([DOI](https://doi.org/10.1103/PhysRev.91.1291)).
* **O. Penrose and L. Onsager (1956)**, *Bose–Einstein Condensation and Liquid
  Helium*, Phys. Rev. **104**, 576–584
  ([DOI](https://doi.org/10.1103/PhysRev.104.576)).
* **P. C. Hohenberg (1967)**, *Existence of Long-Range Order in One and Two
  Dimensions*, Phys. Rev. **158**, 383–386
  ([DOI](https://doi.org/10.1103/PhysRev.158.383)).
* **V. L. Berezinskii (1972)**, *Destruction of Long-Range Order in
  One-Dimensional and Two-Dimensional Systems Possessing a Continuous Symmetry
  Group. II. Quantum Systems*, Sov. Phys. JETP **34**, 610–616.
* **J. M. Kosterlitz and D. J. Thouless (1973)**, *Ordering, metastability and
  phase transitions in two-dimensional systems*, J. Phys. C **6**, 1181–1203
  ([DOI](https://doi.org/10.1088/0022-3719/6/7/010)).
* **E. L. Pollock and D. M. Ceperley (1987)**, *Path-integral computation of
  superfluid densities*, Phys. Rev. B **36**, 8343–8352
  ([DOI](https://doi.org/10.1103/PhysRevB.36.8343)).
* **E. H. Lieb, R. Seiringer, J. P. Solovej, and J. Yngvason (2005)**, *The
  Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars
  **34**, Birkhäuser ([DOI](https://doi.org/10.1007/b137508)).
* **R. Seiringer and D. Ueltschi (2009)**, *Rigorous upper bound on the
  critical temperature of dilute Bose gases*, Phys. Rev. B **80**, 014502
  ([DOI](https://doi.org/10.1103/PhysRevB.80.014502)).
* **V. Betz and D. Ueltschi (2009, 2011)**, *Spatial Random Permutations and
  Infinite Cycles*, Commun. Math. Phys. **285**, 469–501
  ([DOI](https://doi.org/10.1007/s00220-008-0584-4)); *Spatial random
  permutations and Poisson–Dirichlet law of cycle lengths*, Electron. J.
  Probab. **16**, 1173–1192 ([DOI](https://doi.org/10.1214/EJP.v16-901)).
* **A. Deuchert, R. Seiringer, and J. Yngvason (2019)**, *Bose–Einstein
  Condensation in a Dilute, Trapped Gas at Positive Temperature*, Commun. Math.
  Phys. **368**, 723–776 ([DOI](https://doi.org/10.1007/s00220-018-3239-0)).
* **S. Fournais and J. P. Solovej (2020, 2023)**, *The energy of dilute Bose
  gases*, Ann. Math. **192**, 893–976
  ([DOI](https://doi.org/10.4007/annals.2020.192.3.5)); *The energy of dilute
  Bose gases II: The general case*, Invent. Math. **232**, 863–994
  ([DOI](https://doi.org/10.1007/s00222-022-01175-0)).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.12+ (plus `bubblewrap` and
Palomar's `con-ron` on Linux for [`scripts/verify.sh`](scripts/verify.sh)).
Offline static source, metadata, and SHA-256 manifest checking requires only
Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

For full verification on a Linux x86-64 host with `/opt/palomar/PalomarSubmission`
and `/opt/palomar/bin/con-ron` installed, fetch the pinned Mathlib cache once
and run a single parallel pass:

```sh
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```

[`scripts/verify.sh`](scripts/verify.sh) invokes [`scripts/verify.py`](scripts/verify.py)
with fixed single-threaded workers, running five independent tasks (`snapshot`,
`metadata`, `build`, `axioms`, `replay`) in parallel where allowed and comparing
deterministic outputs against [`scripts/reference/`](scripts/reference/) in
fixed order. In the 2026-12-29 UTC Linux x86-64 run (`565.6 s`, exit code `0`),
all 121 targets passed [`Axioms.lean`](Axioms.lean) (`[propext, Classical.choice, Quot.sound]`),
and Lake Comparator with a temporary config enabling
`con-ron --jobs=2 --verified` (keeping [`comparator.json`](comparator.json)
free of `external_kernels`) verified that both `con-ron` (**99,044** accepted
declarations) and Lean 4.36.0's default kernel independently accept `Solution`
(`Your solution is okay!`). All 2,898 `.lean` files in this standalone
repository are byte-for-byte identical to that verified snapshot
(`lean-sha256`: `bb1499c96df33d263813e1ad96ed6ae5d22eb3f603321933c474b4b3462f6feb`).
See [docs/Verification.md](docs/Verification.md) for full timings, memory
measurements, digests, and `PalomarSubmission` static-validation records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification harness, and documentation. As
recorded in [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml),
portions of the foundational planar dependent-mask, 2D heat-kernel, and 3D
summation infrastructure in `BoseGas2D/`, `Gas/`, and `Bulk/` were ported to
Lean 4.36.0 and adapted from two Apache-2.0 repositories by Dave Goel
([`paper_2d-bose-gas-bkt-superfluid-transition`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/91290af982541184d09be8e12230f3aeb1fb5b36/lean)
and [`paper_bose-gas-superfluid-transition-temperature`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/b60c30fea75463ab0697bb4015136ac25c4b0455/lean)).
The high-density unit-disk BKT theorems, all-temperature absence of 2D
condensation, general non-radial 3D cubical construction, simultaneous
thermal-scale superfluidity/BEC/cycles, near-ideal stiffness up to
$(1 - \varepsilon) T_{\mathrm{id}}(\rho)$, thermodynamic response-boundary
convergence, all-temperature excess envelopes, and Ewens / Poisson–Dirichlet
cycle-statistics proofs are developed here. The checks recorded here constitute
a local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check once the repository is public.
