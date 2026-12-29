-- Physical definitions adapted from BoseGas2D.Definitions by Dave Goel.
-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Modified for the unit disk, tagged cycles and the three-dimensional nonradial gas.
module

public import Mathlib

/-!
# Canonical Bose gases with two or three spatial dimensions

The kinetic energy is -Δ per particle. The square torus has period L.
The interaction strength 1/ρ is held fixed at every size in a density
window. Temperature is positive. The twist is the total angle in the
first direction. The density matrix for n+1 particles has trace n+1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat ComplexConjugate

namespace BoseGas2D.Gas

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The vector `L u` of the lattice `L ℤ²`. -/
def period (L : ℝ) (u : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => L * (u i : ℝ)

/-- The fundamental cell `[0,L)²`. -/
def cell (L : ℝ) : Set Plane := {x | ∀ i, x i ∈ Ico 0 L}

/-- The shortest Euclidean length `|z|_L` of a displacement on the torus of side `L`. -/
def torusNorm (L : ℝ) (z : Plane) : ℝ := ⨅ u : Fin 2 → ℤ, ‖z + period L u‖

/-- The kernel `(4πt)⁻¹ exp(-|z|²/(4t))` of `exp(tΔ)`, `t > 0`, on the plane. -/
def heat (t : ℝ) (z : Plane) : ℝ := (4 * Real.pi * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * t))

section Kernels

variable {ι : Type*} [Fintype ι]

/-- The potential energy `∑_{i<j} min(v,m)(x_i - x_j)` with the shortest distances on the torus. -/
def energy [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Plane) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else (min (v (torusNorm L (X i - X j))) m).toReal

/-- The kernel of `exp(tΔ)`, `t > 0`, for several particles on the plane. -/
def freeKernel (t : ℝ) (X Y : ι → Plane) : ℝ := ∏ i, heat t (Y i - X i)

/-- The terms of the Dyson series of `exp(-t(-Δ + U))`, `t > 0`, for a bounded measurable function `U`:
`D₀(t) = exp(tΔ)` and `D_{k+1}(t) = -∫₀ᵗ exp(sΔ) U D_k(t-s) ds`. -/
def dyson (U : (ι → Plane) → ℝ) : ℕ → ℝ → (ι → Plane) → (ι → Plane) → ℝ
  | 0, t, X, Y => freeKernel t X Y
  | k + 1, t, X, Y => -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t - s) Q Y

/-- The kernel of `exp(-t(-Δ + U))`, `t > 0`, on the plane for a bounded measurable function `U`. -/
def boundedKernel (U : (ι → Plane) → ℝ) (t : ℝ) (X Y : ι → Plane) : ℝ := ∑' k, dyson U k t X Y

/-- The interacting kernel on the plane, with the periodic interaction: the limit of the decreasing
kernels of the truncated potentials `min(v,m)`. -/
def planeKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t : ℝ) (X Y : ι → Plane) : ℝ :=
  ⨅ m : ℕ, boundedKernel (energy v L m) t X Y

/-- The kernel of `exp(-t H(θ))` on the torus of side `L` for labelled particles, before the projection to
symmetric states. -/
def gibbsKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t θ : ℝ) (X Y : ι → Plane) : ℂ :=
  ∑' u : ι → Fin 2 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i, (X i - (Y i + period L (u i))) 0 / L : ℝ)) *
      (planeKernel v L t X (fun i => Y i + period L (u i)) : ℂ)

end Kernels

/-- The partition function `Z_N(θ) = Tr exp(-H_N(θ)/T)` on the symmetric space. -/
def partitionFunction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  (N ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Plane | ∀ i, X i ∈ cell L}, gibbsKernel v L (1 / T) θ X (X ∘ π)

/-- The kernel `γ(x,y)` of the one-particle density matrix `N Tr_{2,…,N} Γ` at `N = n + 1`, normalized to trace
`N` where the partition function without twist is positive. -/
def densityMatrix (v : ℝ → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Plane) : ℂ :=
  (n + 1 : ℂ) * ((n + 1)! : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)),
    ∫ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
      gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Plane)
        ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π)) / partitionFunction v L T (n + 1) 0

/-- The superfluid fraction `f_s = L²/(2N) · ∂_θ²(-T log Z_N(θ))` at `θ = 0`, with the real part of `Z_N(θ)`,
which is real by symmetry. -/
def superfluidFraction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ :=
  L ^ 2 / (2 * N) *
    iteratedDeriv 2 (fun θ => -T * Real.log (partitionFunction v L T N θ).re) 0

/-- The estimates of the low-temperature phase at the density `ρ` and the temperature `T`: a positive
partition function, a positive lower bound for the superfluid fraction, and inverse-power bounds with positive exponents for the
one-particle density matrix, uniformly in all large samples of density close to `ρ`. -/
def IsSuperfluidPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop :=
  ∃ a c C μ ν δ L₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < μ ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ a ≤ superfluidFraction v L T (n + 1) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
        c * (1 + torusNorm L z) ^ (-μ) ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν)

/-- The estimates of the high-temperature phase: a positive partition function, and exponential decay of the
superfluid fraction in the size of the sample and of the one-particle density matrix in the distance. -/
def IsNormalPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop :=
  ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ 0 ≤ superfluidFraction v L T (n + 1) ∧
      superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
        0 ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z)

/-- `T_-(ρ)`: the supremum of the `t > 0` such that the low-temperature estimates hold at every
temperature `0 < T < t`. -/
def lowerEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sSup {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, 0 < T → T < s → IsSuperfluidPhase v ρ T}

/-- `T_+(ρ)`: the infimum of the `t > 0` such that the high-temperature estimates hold at every
temperature `T > t`. -/
def upperEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sInf {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, s < T → IsNormalPhase v ρ T}

/-- Unit range, interaction strength equal to the reciprocal target density.
Both parameters are fixed when taking the thermodynamic limit. -/
def disk (ρ r : ℝ) : ℝ≥0∞ := if r ≤ 1 then ENNReal.ofReal (1 / ρ) else 0

/-- The weight of a labelled permutation and a choice of lifts, before division by N! and Z. -/
def liftTrace (ρ L T : ℝ) {N : ℕ} (π : Equiv.Perm (Fin N)) (u : Fin N → Fin 2 → ℤ) : ℝ :=
  ∫ X in {X : Fin N → Plane | ∀ i, X i ∈ cell L},
    planeKernel (disk ρ) L (1 / T) X fun i => X (π i) + period L (u i)

/-- Unnormalized second moment of the total first winding. -/
def windingMass (ρ L T : ℝ) (N : ℕ) : ℝ :=
  (N ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ∑' u : Fin N → Fin 2 → ℤ,
    (∑ i, (u i 0 : ℝ)) ^ 2 * liftTrace ρ L T π u

def spatialMoment (ρ L T : ℝ) (n k : ℕ) :=
  ∫ y in cell L, torusNorm L y ^ k * (densityMatrix (disk ρ) L T n 0 y).re

def correlationLength (ρ L T : ℝ) (n : ℕ) :=
  Real.sqrt (spatialMoment ρ L T n 2 / (4 * spatialMoment ρ L T n 0))

def occupation (ρ L T : ℝ) (n : ℕ) (ψ : Plane → ℂ) : ℂ :=
  ∫ x in cell L, ∫ y in cell L, conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y

open Classical in
/-- The cycle containing label i, including i itself even when it is fixed. -/
def orbit {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (i : ι) : Finset ι :=
  Finset.univ.filter (π.SameCycle i)

/-- Expectation of a bounded observable of the permutation and the lifts. -/
def boseMean (ρ L T : ℝ) (N : ℕ)
    (f : Equiv.Perm (Fin N) → (Fin N → Fin 2 → ℤ) → ℝ) : ℝ :=
  ((N ! : ℝ)⁻¹ * ∑ π, ∑' u, f π u * liftTrace ρ L T π u) /
    (partitionFunction (disk ρ) L T N 0).re

/-- Tag label 0 among n+1 particles. -/
def tagMean (ρ L T : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  boseMean ρ L T (n+1) fun π _ => f (orbit π 0).card

end BoseGas2D.Gas

/-! ## The three-dimensional gas

The interaction is a function of the displacement. For an even input,
periodizing its even part gives the original periodization. -/

namespace Bulk

open Equiv
open BoseGas2D.Gas (orbit)

/-- The Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The vector `L u` of the lattice `L ℤ³`. -/
def period (L : ℝ) (u : Fin 3 → ℤ) : Space := WithLp.toLp 2 fun i => L * (u i : ℝ)

/-- The fundamental cell `[0,L)³`. -/
def cell (L : ℝ) : Set Space := {x | ∀ i, x i ∈ Ico 0 L}

/-- The shortest Euclidean length `|z|_L` of a displacement on the torus of side `L`. -/
def torusNorm (L : ℝ) (z : Space) : ℝ := ⨅ u : Fin 3 → ℤ, ‖z + period L u‖

/-- The kernel `(4πt)^(-3/2) exp(-|z|²/(4t))` of `exp(tΔ)`, `t > 0`, on the covering space. -/
def heat (t : ℝ) (z : Space) : ℝ := (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (4 * t))

section Kernels

variable {ι : Type*} [Fintype ι]

/-- Periodization of the even part of the input potential. -/
def pairValue (v : Space → ℝ≥0∞) (L : ℝ) (z : Space) : ℝ≥0∞ :=
  ∑' u : Fin 3 → ℤ, (v (z + period L u) + v (-(z + period L u))) / 2

/-- The truncated energy on the full configuration. -/
def energy [DecidableEq ι] (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Space) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else (min (pairValue v L (X i - X j)) m).toReal

/-- The kernel of `exp(tΔ)`, `t > 0`, for several particles on the covering space. -/
def freeKernel (t : ℝ) (X Y : ι → Space) : ℝ := ∏ i, heat t (Y i - X i)

/-- The terms of the Dyson series of `exp(-t(-Δ + U))`, `t > 0`, for a bounded measurable function `U`:
`D₀(t) = exp(tΔ)` and `D_{k+1}(t) = -∫₀ᵗ exp(sΔ) U D_k(t-s) ds`. -/
def dyson (U : (ι → Space) → ℝ) : ℕ → ℝ → (ι → Space) → (ι → Space) → ℝ
  | 0, t, X, Y => freeKernel t X Y
  | k + 1, t, X, Y => -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t - s) Q Y

/-- The kernel of `exp(-t(-Δ + U))`, `t > 0`, on the covering space for a bounded measurable function `U`. -/
def boundedKernel (U : (ι → Space) → ℝ) (t : ℝ) (X Y : ι → Space) : ℝ := ∑' k, dyson U k t X Y

/-- The interacting kernel on the covering space, with the periodic interaction: the limit of the decreasing
kernels of the truncated potentials `min(v,m)`. -/
def planeKernel [DecidableEq ι] (v : Space → ℝ≥0∞) (L t : ℝ) (X Y : ι → Space) : ℝ :=
  ⨅ m : ℕ, boundedKernel (energy v L m) t X Y

/-- The kernel of `exp(-t H(θ))` on the torus of side `L` for labelled particles, before the projection to
symmetric states. -/
def gibbsKernel [DecidableEq ι] (v : Space → ℝ≥0∞) (L t θ : ℝ) (X Y : ι → Space) : ℂ :=
  ∑' u : ι → Fin 3 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i, (X i - (Y i + period L (u i))) 0 / L : ℝ)) *
      (planeKernel v L t X (fun i => Y i + period L (u i)) : ℂ)

end Kernels

/-- The partition function `Z_N(θ) = Tr exp(-H_N(θ)/T)` on the symmetric space. -/
def partitionFunction (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  (N ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Space | ∀ i, X i ∈ cell L}, gibbsKernel v L (1 / T) θ X (X ∘ π)

/-- The kernel `γ(x,y)` of the one-particle density matrix `N Tr_{2,…,N} Γ` at `N = n + 1`, normalized to trace
`N` where the partition function without twist is positive. -/
def densityMatrix (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Space) : ℂ :=
  (n + 1 : ℂ) * ((n + 1)! : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)),
    ∫ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Space)
        ((Fin.cons y X : Fin (n + 1) → Space) ∘ π)) / partitionFunction v L T (n + 1) 0

/-- The superfluid fraction `f_s = L²/(2N) · ∂_θ²(-T log Z_N(θ))` at `θ = 0`, with the real part of `Z_N(θ)`,
which is real by symmetry. -/
def superfluidFraction (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ :=
  L ^ 2 / (2 * N) *
    iteratedDeriv 2 (fun θ => -T * Real.log (partitionFunction v L T N θ).re) 0

/-- No radial symmetry or positive core is required. -/
structure IsRepulsive (v : Space → ℝ≥0∞) : Prop where
  measurable : Measurable v
  even : ∀ x, v (-x) = v x
  bounded : ∃ A : ℝ, 0 < A ∧ ∀ x, v x ≤ ENNReal.ofReal A
  finite_range : ∃ R : ℝ, 0 < R ∧ ∀ x, R < ‖x‖ → v x = 0

def spatialMoment (v : Space → ℝ≥0∞) (L T : ℝ) (n k : ℕ) :=
  ∫ y in cell L, torusNorm L y ^ k * (densityMatrix v L T n 0 y).re

def occupation (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (ψ : Space → ℂ) : ℂ :=
  ∫ x in cell L, ∫ y in cell L, conj (ψ x) * densityMatrix v L T n x y * ψ y

def liftTrace (v : Space → ℝ≥0∞) (L T : ℝ) {N : ℕ}
    (π : Perm (Fin N)) (u : Fin N → Fin 3 → ℤ) : ℝ :=
  ∫ X in {X : Fin N → Space | ∀ i, X i ∈ cell L},
    planeKernel v L (1 / T) X fun i => X (π i) + period L (u i)

def boseMean (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ)
    (f : Perm (Fin N) → (Fin N → Fin 3 → ℤ) → ℝ) : ℝ :=
  ((N ! : ℝ)⁻¹ * ∑ π, ∑' u, f π u * liftTrace v L T π u) /
    (partitionFunction v L T N 0).re

def tagMean (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  boseMean v L T (n+1) fun π _ => f (orbit π 0).card

/-- Probability that two uniformly sampled distinct labels share a permutation cycle, for n ≥ 1. -/
def pairProbability (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) : ℝ :=
  boseMean v L T (n+1) (fun π _ =>
    (∑ i, (((orbit π i).card - 1 : ℕ) : ℝ)) / (((n+1:ℕ):ℝ) * n))

def strength (v : Space → ℝ≥0∞) : ℝ := (∫⁻ z, v z).toReal

/-- Upper bound for removing one particle when the actual density is at
most R times the target. It includes the heat trace normalization. -/
def insertionCost (v : Space → ℝ≥0∞) (ρ T R : ℝ) : ℝ :=
  (4 * Real.pi * (1 / T)) ^ (3/2:ℝ) * R * ρ * Real.exp (R * ρ * strength v / T)

def vacuum (k : ℕ) : ℝ := (4 * Real.pi * k) ^ (-(3/2:ℝ))

def critical : ℝ := ∑' k : ℕ, vacuum (k+1)

def idealTemperature (ρ : ℝ) := (ρ / critical) ^ (2/3:ℝ)

/-- A unit ball with the two caps perpendicular to the first axis removed. -/
def clipped (x : Space) : ℝ≥0∞ := if ‖x‖ ≤ 1 ∧ |x 0| ≤ 9/10 then 1 else 0

def clippedCore (ρ : ℝ) (x : Space) := ENNReal.ofReal (1/ρ) * clipped x

end Bulk
