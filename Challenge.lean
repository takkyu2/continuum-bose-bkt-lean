-- Physical definitions adapted from BoseGas2D.Definitions by Dave Goel.
-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Modified for two- and three-dimensional continuum gases and the independent Palomar statements.
module

public import Mathlib

/-!
# A continuum BKT transition, 3D superfluidity, condensation and macroscopic cycles

Kinetic energy -Δ per particle, fixed repulsion at given ρ, period L and total twist angle.
The density matrix of the n+1 particle state has trace n+1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Nat ComplexConjugate

namespace BoseGas2D.Gas
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)
def period (L : ℝ) (u : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => L * (u i : ℝ)
def cell (L : ℝ) : Set Plane := {x | ∀ i, x i ∈ Ico 0 L}
def torusNorm (L : ℝ) (z : Plane) : ℝ := ⨅ u : Fin 2 → ℤ, ‖z + period L u‖
def heat (t : ℝ) (z : Plane) : ℝ := (4 * Real.pi * t)⁻¹ * Real.exp (-‖z‖^2 / (4 * t))
section Kernels

variable {ι : Type*} [Fintype ι]
def energy [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Plane) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else (min (v (torusNorm L (X i - X j))) m).toReal
def freeKernel (t : ℝ) (X Y : ι → Plane) : ℝ := ∏ i, heat t (Y i - X i)
def dyson (U : (ι → Plane) → ℝ) : ℕ → ℝ → (ι → Plane) → (ι → Plane) → ℝ
  | 0, t, X, Y => freeKernel t X Y
  | k + 1, t, X, Y => -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t - s) Q Y
def boundedKernel (U : (ι → Plane) → ℝ) (t : ℝ) (X Y : ι → Plane) : ℝ := ∑' k, dyson U k t X Y
def planeKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t : ℝ) (X Y : ι → Plane) : ℝ :=
  ⨅ m : ℕ, boundedKernel (energy v L m) t X Y
def gibbsKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t θ : ℝ) (X Y : ι → Plane) : ℂ := ∑' u : ι → Fin 2 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i, (X i - (Y i + period L (u i))) 0 / L : ℝ)) *
      (planeKernel v L t X (fun i => Y i + period L (u i)) : ℂ)

end Kernels
def partitionFunction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ := (N ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Plane | ∀ i, X i ∈ cell L}, gibbsKernel v L (1 / T) θ X (X ∘ π)
def densityMatrix (v : ℝ → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Plane) : ℂ :=
  (n + 1 : ℂ) * ((n + 1)! : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)), ∫ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
      gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Plane)
        ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π)) / partitionFunction v L T (n + 1) 0
def superfluidFraction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ := L^2 / (2 * N) *
    iteratedDeriv 2 (fun θ => -T * Real.log (partitionFunction v L T N θ).re) 0
def IsSuperfluidPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop :=
  ∃ a c C μ ν δ L₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < μ ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L^2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ a ≤ superfluidFraction v L T (n + 1) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
        c * (1 + torusNorm L z) ^ (-μ) ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν)
def IsNormalPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop := ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L^2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ 0 ≤ superfluidFraction v L T (n + 1) ∧
      superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧ 0 ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z)
def lowerEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sSup {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, 0 < T → T < s → IsSuperfluidPhase v ρ T}
def upperEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sInf {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, s < T → IsNormalPhase v ρ T}
def disk (ρ r : ℝ) : ℝ≥0∞ := if r ≤ 1 then ENNReal.ofReal (1 / ρ) else 0
def liftTrace (ρ L T : ℝ) {N : ℕ} (π : Equiv.Perm (Fin N)) (u : Fin N → Fin 2 → ℤ) : ℝ :=
  ∫ X in {X : Fin N → Plane | ∀ i, X i ∈ cell L}, planeKernel (disk ρ) L (1 / T) X fun i => X (π i) + period L (u i)
def windingMass (ρ L T : ℝ) (N : ℕ) : ℝ := (N ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ∑' u : Fin N → Fin 2 → ℤ,
    (∑ i, (u i 0 : ℝ))^2 * liftTrace ρ L T π u
def spatialMoment (ρ L T : ℝ) (n k : ℕ) := ∫ y in cell L, torusNorm L y ^ k * (densityMatrix (disk ρ) L T n 0 y).re
def correlationLength (ρ L T : ℝ) (n : ℕ) := Real.sqrt (spatialMoment ρ L T n 2 / (4 * spatialMoment ρ L T n 0))
def occupation (ρ L T : ℝ) (n : ℕ) (ψ : Plane → ℂ) : ℂ :=
  ∫ x in cell L, ∫ y in cell L, conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y
open Classical in
def orbit {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (i : ι) : Finset ι := Finset.univ.filter (π.SameCycle i)
def boseMean (ρ L T : ℝ) (N : ℕ)
    (f : Equiv.Perm (Fin N) → (Fin N → Fin 2 → ℤ) → ℝ) : ℝ := ((N ! : ℝ)⁻¹ * ∑ π, ∑' u, f π u * liftTrace ρ L T π u) /
    (partitionFunction (disk ρ) L T N 0).re
def tagMean (ρ L T : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ := boseMean ρ L T (n+1) fun π _ => f (orbit π 0).card
def projected {n : ℕ} (z : Plane) (u : Fin n → Fin 2 → ℤ) : ℝ := ∑ k, z k * ∑ i, (u i k : ℝ)
def twistedZ (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) : ℂ :=
  (n ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
    Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) * (liftTrace ρ L T π u : ℂ)
def windProb (ρ L T : ℝ) (N : ℕ) (w : Fin 2 → ℤ) :=
  boseMean ρ L T N fun _ u => if ∑ i, u i = w then 1 else 0
def windCycleProb (ρ L T : ℝ) (N : ℕ) (D : ℝ) := boseMean ρ L T N fun π u =>
    if ∃ i, D < ((orbit π i).card : ℝ) ∧ (∑ j ∈ orbit π i, u j) ≠ 0 then 1 else 0
def axisProbability (ρ L T : ℝ) (N : ℕ) :=
  boseMean ρ L T N fun _ u => if (∑ i, u i) ⟨0,Nat.zero_lt_succ 1⟩ = 0 then 0 else 1
def periodicHeat (L t : ℝ) (z : Plane) : ℝ := ∑' u : Fin 2 → ℤ, heat t (z + period L u)
theorem unit_disk_gibbs {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∀ X Y : Fin (n + 1) → Plane, HasSum
      (fun k => dyson (energy (disk ρ) L 1) k (1 / T) X Y) (planeKernel (disk ρ) L (1 / T) X Y) ∧
      Summable (fun k => |dyson (energy (disk ρ) L 1) k (1 / T) X Y|) ∧ 0 < planeKernel (disk ρ) L (1 / T) X Y ∧
      planeKernel (disk ρ) L (1 / T) X Y ≤ freeKernel (1 / T) X Y) ∧
    0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧ (∀ θ, (partitionFunction (disk ρ) L T (n + 1) θ).im = 0) ∧
    superfluidFraction (disk ρ) L T (n + 1) =
      L^2 * T / (2 * (n + 1 : ℕ)) * (windingMass ρ L T (n + 1) / (partitionFunction (disk ρ) L T (n + 1) 0).re) ∧
    (0 ≤ superfluidFraction (disk ρ) L T (n + 1) ∧ superfluidFraction (disk ρ) L T (n + 1) ≤ 1) ∧
    (∀ x, (densityMatrix (disk ρ) L T n x x).re = (n + 1 : ℝ) / L^2) ∧
    ∀ x y, (densityMatrix (disk ρ) L T n x y).im = 0 ∧
      0 ≤ (densityMatrix (disk ρ) L T n x y).re ∧ (densityMatrix (disk ρ) L T n x y).re ≤ (n + 1 : ℝ) / L^2 := by sorry
theorem unit_disk_bkt {Θ : ℝ} (hΘ : 0 < Θ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀,
      (∀ T, 0 < T → T ≤ Θ → IsSuperfluidPhase (disk ρ) ρ T) ∧
      (∀ T, 64 * Real.pi * ρ ≤ T → IsNormalPhase (disk ρ) ρ T) ∧ (Θ : EReal) ≤ lowerEndpoint (disk ρ) ρ ∧
      lowerEndpoint (disk ρ) ρ ≤ upperEndpoint (disk ρ) ρ ∧
      upperEndpoint (disk ρ) ρ ≤ ((64 * Real.pi * ρ : ℝ) : EReal) := by sorry
theorem unit_disk_isotropy {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∀ θ, twistedZ ρ L T n (WithLp.toLp 2 ![1,0]) θ = partitionFunction (disk ρ) L T n θ) ∧
    ∀ z : Plane, (∀ θ, (twistedZ ρ L T n z θ).im = 0) ∧
      L^2 / (2 * n) * iteratedDeriv 2 (fun θ => -T * Real.log (twistedZ ρ L T n z θ).re) 0 =
        ‖z‖^2 * superfluidFraction (disk ρ) L T n := by sorry
theorem unit_disk_diamagnetic {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Plane) (θ : ℝ) :
    0 < (twistedZ ρ L T n z θ).re ∧
    0 ≤ -T * Real.log ((twistedZ ρ L T n z θ).re / (partitionFunction (disk ρ) L T n 0).re) ∧
    -T * Real.log ((twistedZ ρ L T n z θ).re / (partitionFunction (disk ρ) L T n 0).re) ≤
      n / L^2 * ‖z‖^2 * θ^2 := by sorry
theorem unit_disk_rigidity (Θ : ℝ) : ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
        ∀ (z : Plane) (θ : ℝ), (∀ i, |θ * z i| ≤ Real.pi) → a * ρ * ‖z‖^2 * θ^2 ≤
            -T * Real.log ((twistedZ ρ L T (n+1) z θ).re / (partitionFunction (disk ρ) L T (n+1) 0).re) := by sorry
theorem unit_disk_winding_gaussian {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) (w : Fin 2 → ℤ) : 0 ≤ windProb ρ L T n w ∧ windProb ρ L T n w ≤
      Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)*T*L^2/(4*n))) * windProb ρ L T n 0 := by sorry
theorem unit_disk_winding_points (Θ : ℝ) :
    ∃ ρ₀ c C δ : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
        ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤ C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) ∧
          ((w 0 : ℝ)^2 + (w 1 : ℝ)^2 ≤ δ * (ρ/T) → c * (T/ρ) ≤ windProb ρ L T (n+1) w) := by sorry
theorem unit_disk_winding_window (Θ : ℝ) : ∃ ρ₀ a c C K : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
    ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
      ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤ C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) ∧
        ∀ s : ℝ, s ≤ a*(ρ/T) → (∀ i, |(w i : ℝ)| ≤ s) →
          c * Real.exp (-(K*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T (n+1) w := by sorry
theorem unit_disk_boxes (Θ : ℝ) : ∃ ρ₀ L₀ d a W C v h y c U K : ℝ,
      1 ≤ ρ₀ ∧ 0 < L₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < C ∧ 0 < v ∧ 0 < h ∧ 0 < y ∧ 0 < c ∧ 0 < U ∧ 0 < K ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        0 < (partitionFunction (disk ρ) L T (n+1) 0).re ∧ a ≤ superfluidFraction (disk ρ) L T (n+1) ∧
        (∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x+z)).im = 0 ∧
          d * ρ * (1 + torusNorm L z) ^ (-(W/ρ)) ≤ (densityMatrix (disk ρ) L T n x (x+z)).re ∧
          (densityMatrix (disk ρ) L T n x (x+z)).re ≤ C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ))) ∧
        (∀ (z : Plane) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) → min (T * Real.log ((n+1:ℝ)^2)) (h * ρ * ‖z‖^2 * θ^2) ≤
            -T * Real.log ((twistedZ ρ L T (n+1) z θ).re / (partitionFunction (disk ρ) L T (n+1) 0).re)) ∧
        ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
          U * (T/ρ) * Real.exp (-(((w 0:ℝ)^2 + (w 1:ℝ)^2)/(8 * (ρ/T)))) ∧ ∀ s : ℝ, (∀ i, |(w i:ℝ)| ≤ s) →
            (s ≤ y*(ρ/T) ∨ (n+1:ℝ) ≤ y*(ρ/T) ∨ ∃ u : Fin 2 → ℤ, ∀ i, |((w-(n+1) • u) i:ℝ)| ≤ y*(ρ/T)) →
            c * Real.exp (-(K*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T (n+1) w := by sorry
theorem unit_disk_winding_boost {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) (w u : Fin 2 → ℤ) :
    let r := fun w : Fin 2 → ℤ => (w 0:ℝ)^2 + (w 1:ℝ)^2
    windProb ρ L T n (w+n • u) = Real.exp (-((r (w+n • u)-r w) * T * L^2 / (4*n))) * windProb ρ L T n w := by sorry
theorem unit_disk_short_winding {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ ∀ L, 1 ≤ L → ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 →
      1 - windProb ρ L T (n+1) 0 - C * Real.exp (-c*L) ≤ windCycleProb ρ L T (n+1) (ε*L) := by sorry
theorem unit_disk_winding_cycles (Θ : ℝ) : ∃ ρ₀ C : ℝ, 1 ≤ ρ₀ ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ ε L₀ : ℝ, 0 < ε ∧ 0 < L₀ ∧ 1/2 ≤ 1 - C*(T/ρ) ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
          1 - C*(T/ρ) ≤ windCycleProb ρ L T (n+1) (ε*L) := by sorry
theorem unit_disk_power_law (Θ : ℝ) :
    ∃ ρ₀ d a W C v : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < C ∧ 0 < v ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
          0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧ a ≤ superfluidFraction (disk ρ) L T (n + 1) ∧
          ∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x + z)).im = 0 ∧
            d * ρ * (1 + torusNorm L z) ^ (-(W/ρ)) ≤ (densityMatrix (disk ρ) L T n x (x + z)).re ∧
            (densityMatrix (disk ρ) L T n x (x + z)).re ≤ C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ)) := by sorry
theorem unit_disk_constant_orbital (Θ : ℝ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
        ∀ ε : ℝ, 0 < ε → ∃ δ L₀ : ℝ, 0 < δ ∧ 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L^2 - ρ| ≤ δ →
            ∫⁻ x in cell L, ∫⁻ y in cell L, ENNReal.ofReal (densityMatrix (disk ρ) L T n x y).re ≤
              ENNReal.ofReal (ε * (n + 1 : ℕ) * L^2) := by sorry
theorem unit_disk_maximal {ρ L T : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/L:ℝ) : ℂ)‖^2)) = 1 ∧
    occupation ρ L T n (fun _ => ((1/L:ℝ) : ℂ)) = (spatialMoment ρ L T n 0 : ℂ) ∧
    ∀ ψ : Plane → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖^2)) = 1 →
      ‖occupation ρ L T n ψ‖ ≤ spatialMoment ρ L T n 0 := by sorry
theorem unit_disk_exponential_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 6 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → ∀ x y : Plane,
      c * Real.exp (-C * torusNorm L (y-x)) ≤ (densityMatrix (disk ρ) L T n x y).re := by sorry
theorem unit_disk_winding_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 6 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
      c * Real.exp (-C*L) ≤ axisProbability ρ L T (n+1) ∧
      L^2*T/(2*((n+1:ℕ):ℝ)) * axisProbability ρ L T (n+1) ≤ superfluidFraction (disk ρ) L T (n+1) ∧
      c * Real.exp (-C*L) ≤ superfluidFraction (disk ρ) L T (n+1) := by sorry
theorem unit_disk_cycle_exponential {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n k : ℕ) (L : ℝ), 1 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → 1 ≤ k → k ≤ n+1 →
      c * Real.exp (-C*k) ≤ tagMean ρ L T n (fun l => if l = k then 1 else 0) := by sorry
theorem unit_disk_heat_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → b ≤ spatialMoment ρ L T n 0 ∧
      ∀ x y, periodicHeat L (1/T) (y-x) * b ≤ (densityMatrix (disk ρ) L T n x y).re := by sorry
theorem unit_disk_normal_length {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) (hq : 4 * Real.pi * (1 / T) * 2 * ρ * Real.exp (2 * Real.pi / T) < 1) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
      b ≤ spatialMoment ρ L T n 0 ∧ spatialMoment ρ L T n 0 ≤ D ∧ correlationLength ρ L T n ≤ D := by sorry
theorem unit_disk_low_moments (Θ : ℝ) : ∃ ρ₀ a b c W : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < W ∧ W ≤ ρ₀ ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
          ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 → a * ρ * L^(2-W/ρ) ≤ spatialMoment ρ L T n 0 ∧
            b * ρ * L^(4-W/ρ) ≤ spatialMoment ρ L T n 2 ∧ c * L^(1-(W/ρ)/4) ≤ correlationLength ρ L T n := by sorry
theorem unit_disk_normal_moments {ρ T R : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) (hR : 0 < R) (hq : 4 * Real.pi * (1 / T) * R * ρ * Real.exp (R * Real.pi / T) < 1)
    (k : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n+1 : ℕ) : ℝ) ≤ R*ρ*L^2 →
      spatialMoment ρ L T n k ≤ D := by sorry
theorem unit_disk_all_temperatures {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) : ∃ C ν L₀ : ℝ, 0 < C ∧ 0 < ν ∧ 0 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
        ∀ x y : Plane, ‖densityMatrix (disk ρ) L T n x y‖ ≤ C * (1 + torusNorm L (y - x)) ^ (-ν) := by sorry
theorem unit_disk_no_condensation {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) : ∃ D α L₀ : ℝ, 0 < D ∧ 0 < α ∧ 1 ≤ L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
      ∀ ψ : Plane → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖^2)) = 1 → (∫⁻ x in cell L, ∫⁻ y in cell L,
          ENNReal.ofReal ‖conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y‖ ≤ ENNReal.ofReal (D * L ^ (2 - α))) ∧
        ‖∫ x in cell L, ∫ y in cell L, conj (ψ x) * densityMatrix (disk ρ) L T n x y * ψ y‖ ≤
          D * L ^ (2 - α) := by sorry
theorem unit_disk_normal {ρ T R : ℝ} (hρ : 0 < ρ) (hTpos : 0 < T) (hR : 0 < R)
    (hq : 4 * Real.pi * (1 / T) * R * ρ * Real.exp (R * Real.pi / T) < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L^2 → 0 < (partitionFunction (disk ρ) L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction (disk ρ) L T (n + 1) ∧ superfluidFraction (disk ρ) L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x + z)).im = 0 ∧
          0 ≤ (densityMatrix (disk ρ) L T n x (x + z)).re ∧
          (densityMatrix (disk ρ) L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by sorry
theorem unit_disk_log_normal {ρ : ℝ} (hρ : Real.exp 10 ≤ ρ) :
    (∀ T, 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T → IsNormalPhase (disk ρ) ρ T) ∧
    upperEndpoint (disk ρ) ρ ≤
      ((4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) : ℝ) : EReal) := by sorry
theorem unit_disk_corrected_normal {ρ : ℝ} (hρ : Real.exp 32 ≤ ρ) :
    (∀ T, 4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) ≤ T → IsNormalPhase (disk ρ) ρ T) ∧
    upperEndpoint (disk ρ) ρ ≤ ((4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) : ℝ) : EReal) := by sorry
theorem unit_disk_normal_diagnostics {ρ T : ℝ} (hρ : Real.exp 32 ≤ ρ)
    (h : 4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) ≤ T) : ∃ r c C : ℝ, 1 < r ∧ 0 < c ∧ 0 < C ∧
      (∀ k, ∃ A : ℝ, ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        spatialMoment ρ L T n k ≤ A) ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        correlationLength ρ L T n ≤ C ∧ tagMean ρ L T n (fun k => Real.exp (c*k)) ≤ C ∧
        ∀ d : ℕ, (d:ℝ)*Real.exp (c*d) * boseMean ρ L T (n+1)
          (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1:ℕ):ℝ)*C := by sorry
theorem unit_disk_upper_scale {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ, 1 < ρ₀ ∧ ∀ ρ ≥ ρ₀,
      upperEndpoint (disk ρ) ρ ≤ (((4 * Real.pi + ε) * ρ / Real.log ρ : ℝ) : EReal) := by sorry
theorem unit_disk_every_length {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T)
    (n k : ℕ) (L : ℝ) (hL : 1 ≤ L) (hn : ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ))
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * L^2) (hk : 1 ≤ k) (hkn : k ≤ n+1) :
    ((4 * Real.pi * (k * (1 / T)))⁻¹ * Real.exp (-(k^2 / ρ + k * 2 * Real.pi) / T)) /
      (2 * ρ * ((1 + 8 * (T+1)/ρ) * Real.exp 1)^k) ≤
      tagMean ρ L T n (fun l => if l = k then 1 else 0) := by sorry
theorem unit_disk_long_cycles (Θ : ℝ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ c : ℝ, 0 < L₀ ∧ 0 < c ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 → ∀ R : ℝ, 1 ≤ R → R ≤ L →
            c * √(1 + Real.log R) ≤ tagMean ρ L T n (fun i => min (i:ℝ) R) := by sorry
theorem unit_disk_normal_cycles {ρ T : ℝ} (hρ : Real.exp 10 ≤ ρ)
    (h : 4 * Real.pi * ρ / (Real.log ρ - 2 * Real.log (Real.log ρ) - 4) ≤ T) :
    ∃ R C : ℝ, 1 < R ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ρ/2 * L^2 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ R * ρ * L^2 →
      tagMean ρ L T n (fun k => Real.exp (1 / T / 2 * k)) ≤ C ∧
      ∀ d : ℕ, (d : ℝ) * Real.exp (1 / T / 2 * d) * boseMean ρ L T (n+1)
        (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1 : ℕ) : ℝ) * C := by sorry

end BoseGas2D.Gas

namespace Bulk
open Equiv
open BoseGas2D.Gas (orbit)
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
def period (L : ℝ) (u : Fin 3 → ℤ) : Space := WithLp.toLp 2 fun i => L * (u i : ℝ)
def cell (L : ℝ) : Set Space := {x | ∀ i, x i ∈ Ico 0 L}
def torusNorm (L : ℝ) (z : Space) : ℝ := ⨅ u : Fin 3 → ℤ, ‖z + period L u‖
def heat (t : ℝ) (z : Space) : ℝ := (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z‖^2 / (4 * t))

section Kernels
variable {ι : Type*} [Fintype ι]
def pairValue (v : Space → ℝ≥0∞) (L : ℝ) (z : Space) : ℝ≥0∞ :=
  ∑' u : Fin 3 → ℤ, (v (z + period L u) + v (-(z + period L u))) / 2
def energy [DecidableEq ι] (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Space) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else (min (pairValue v L (X i - X j)) m).toReal
def freeKernel (t : ℝ) (X Y : ι → Space) : ℝ := ∏ i, heat t (Y i - X i)
def dyson (U : (ι → Space) → ℝ) : ℕ → ℝ → (ι → Space) → (ι → Space) → ℝ
  | 0, t, X, Y => freeKernel t X Y
  | k + 1, t, X, Y => -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t - s) Q Y
def boundedKernel (U : (ι → Space) → ℝ) (t : ℝ) (X Y : ι → Space) : ℝ := ∑' k, dyson U k t X Y
def planeKernel [DecidableEq ι] (v : Space → ℝ≥0∞) (L t : ℝ) (X Y : ι → Space) : ℝ :=
  ⨅ m : ℕ, boundedKernel (energy v L m) t X Y
def gibbsKernel [DecidableEq ι] (v : Space → ℝ≥0∞) (L t θ : ℝ) (X Y : ι → Space) : ℂ := ∑' u : ι → Fin 3 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i, (X i - (Y i + period L (u i))) 0 / L : ℝ)) *
      (planeKernel v L t X (fun i => Y i + period L (u i)) : ℂ)

end Kernels
def partitionFunction (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ := (N ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Space | ∀ i, X i ∈ cell L}, gibbsKernel v L (1 / T) θ X (X ∘ π)
def densityMatrix (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Space) : ℂ :=
  (n + 1 : ℂ) * ((n + 1)! : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)), ∫ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Space)
        ((Fin.cons y X : Fin (n + 1) → Space) ∘ π)) / partitionFunction v L T (n + 1) 0
def superfluidFraction (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ := L^2 / (2 * N) *
    iteratedDeriv 2 (fun θ => -T * Real.log (partitionFunction v L T N θ).re) 0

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
    (π : Perm (Fin N)) (u : Fin N → Fin 3 → ℤ) : ℝ := ∫ X in {X : Fin N → Space | ∀ i, X i ∈ cell L},
    planeKernel v L (1 / T) X fun i => X (π i) + period L (u i)
def boseMean (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ)
    (f : Perm (Fin N) → (Fin N → Fin 3 → ℤ) → ℝ) : ℝ := ((N ! : ℝ)⁻¹ * ∑ π, ∑' u, f π u * liftTrace v L T π u) /
    (partitionFunction v L T N 0).re
def tagMean (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ := boseMean v L T (n+1) fun π _ => f (orbit π 0).card
def pairProbability (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) : ℝ := boseMean v L T (n+1) (fun π _ =>
    (∑ i, (((orbit π i).card - 1 : ℕ) : ℝ)) / (((n+1:ℕ):ℝ) * n))
def strength (v : Space → ℝ≥0∞) : ℝ := (∫⁻ z, v z).toReal
def insertionCost (v : Space → ℝ≥0∞) (ρ T R : ℝ) : ℝ :=
  (4 * Real.pi * (1 / T)) ^ (3/2:ℝ) * R * ρ * Real.exp (R * ρ * strength v / T)
def vacuum (k : ℕ) : ℝ := (4 * Real.pi * k) ^ (-(3/2:ℝ))
def critical : ℝ := ∑' k : ℕ, vacuum (k+1)
def idealTemperature (ρ : ℝ) := (ρ / critical) ^ (2/3:ℝ)
def clipped (x : Space) : ℝ≥0∞ := if ‖x‖ ≤ 1 ∧ |x 0| ≤ 9/10 then 1 else 0
def clippedCore (ρ : ℝ) (x : Space) := ENNReal.ofReal (1/ρ) * clipped x
def projected {n : ℕ} (z : Space) (u : Fin n → Fin 3 → ℤ) : ℝ := ∑ k, z k * ∑ i, (u i k : ℝ)
def twistedZ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
    Complex.exp (Complex.I * (-(θ * projected z u) : ℝ)) * (liftTrace v L T π u : ℂ)
def stiffness (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) : ℝ :=
  L^2 / ((2:ℕ) * (n:ℝ)) * iteratedDeriv 2 (fun θ => -T * Real.log (twistedZ v L T n z θ).re) 0

def orderBounds (v : Space → ℝ≥0∞) (ρ L T : ℝ) (n : ℕ) (a d c : ℝ) : Prop :=
  0 < (partitionFunction v L T (n+1) 0).re ∧ a ≤ superfluidFraction v L T (n+1) ∧
  (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ d * ρ ≤ (densityMatrix v L T n x y).re ∧
    (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
  d/((2:ℕ):ℝ) * (n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ (n+1:ℝ) ∧
  c^2/((2:ℕ):ℝ) ≤ pairProbability v L T n ∧
  c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
  c ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0)

def twistBounds (v : Space → ℝ≥0∞) (ρ L T : ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ z, a/((2:ℕ):ℝ) * ‖z‖^2 ≤ stiffness v L T (n+1) z ∧ ∀ θ, (∀ i, |θ * z i| ≤ Real.pi) →
    a * ρ * L * ‖z‖ ^ 2 * θ ^ 2 ≤ -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re)

def normalBounds (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ)
    (C c B b : ℝ) (D : ℕ → ℝ) : Prop :=
  let r := ((n+1:ℕ):ℝ)/L^3
  let u := Real.sqrt T * L
  let t := r / (Real.sqrt T)^3
  let p := ((2:ℕ):ℝ) * C * t^2 * u * Real.exp (-c*u)
  let P := boseMean v L T (n+1)
    (fun _ w => if ∃ i, ∑ j, w j i ≠ 0 then 1 else 0)
  0 < (partitionFunction v L T (n+1) 0).re ∧ (∀ z, 0 ≤ stiffness v L T (n+1) z ∧
    stiffness v L T (n+1) z ≤ C * t * Real.exp (-c*u) * ‖z‖^2) ∧ P ≤ p ∧
  (∀ z θ,
    let q := (twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re
    1 - q ≤ ((2:ℕ):ℝ) * P ∧ (p ≤ 1/((4:ℕ):ℝ) → -Real.log q ≤ ((4:ℕ):ℝ)*p)) ∧
  (∀ x z, (densityMatrix v L T n x (x+z)).im = 0 ∧ 0 ≤ (densityMatrix v L T n x (x+z)).re ∧
    (densityMatrix v L T n x (x+z)).re ≤ C * r * Real.exp (-c * Real.sqrt T * torusNorm L z)) ∧
  (∀ k, 0 ≤ spatialMoment v L T n k ∧ spatialMoment v L T n k * (Real.sqrt T)^k ≤ D k * t) ∧
  tagMean v L T n (fun k => Real.exp (b*k)) ≤ B ∧ pairProbability v L T n ≤ B / b / n ∧
  ∀ d : ℕ, (d:ℝ) * Real.exp (b*d) * boseMean v L T (n+1)
    (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1:ℕ):ℝ) * B

def windProb (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (w : Fin 3 → ℤ) :=
  boseMean v L T N fun _ u => if ∑ i, u i = w then 1 else 0
open Classical in
def sectorMean (v : Space → ℝ≥0∞) (L T : ℝ) (N : ℕ) (E : Set (Fin 3 → ℤ))
    (F : Perm (Fin N) → ℝ) : ℝ :=
  boseMean v L T N (fun π u => F π * (if ∑ i, u i ∈ E then 1 else 0))
def sectorCycles (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (E : Set (Fin 3 → ℤ)) (d : ℝ) : Prop :=
  let Q := sectorMean v L T (n+1) E
  let P := Q (fun _ => 1)
  d*P ≤ Q (fun π => if d*(n+1) ≤ ((orbit π ⟨0, Nat.succ_pos n⟩).card:ℝ) then 1 else 0) ∧
  d^2/((2:ℕ):ℝ)*P ≤ Q (fun π => (∑ i, (((orbit π i).card-1:ℕ):ℝ)) / (((n+1:ℕ):ℝ)*n))

open Classical in
def sectorRanks (r : ℕ) (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ)
    (E : Set (Fin 3 → ℤ)) (d : ℝ) : Prop :=
  let Q := sectorMean v L T (n+1) E
  d * Q (fun _ => 1) ≤ Q (fun π =>
    if ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧
      ∀ i, d*(n+1) ≤ ((orbit π (I i)).card:ℝ) then 1 else 0)

namespace Winding
variable {n : ℕ}
abbrev Event (n : ℕ) := Perm (Fin n) → (Fin n → Fin 3 → ℤ) → Prop
open Classical in
def prob (v : Space → ℝ≥0∞) (L T : ℝ) (F : Event n) : ℝ :=
  boseMean v L T n fun π u => if F π u then 1 else 0
def slice (w : Fin 3 → ℤ) (F : Event n) : Event n := fun π u => ∑ i, u i = w ∧ F π u
end Winding

namespace Lap
open Classical Winding
variable {n : ℕ}
def running (L q : ℝ) (b : Fin 3 → ℤ) {n : ℕ} : Event n := fun π u => ∃ i : Fin n, q*(orbit π i).card <
    ‖period L ((∑ j ∈ orbit π i, u j) - (orbit π i).card • b)‖
def moving (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) := Finset.univ.filter (fun i => (∑ j ∈ orbit π i, u j) ≠ 0)
def carriers (L q r : ℝ) {n : ℕ} : Event n :=
  fun π u => r < q * (moving π u).card ∧ ∀ i ∈ moving π u, L ≤ q*(orbit π i).card
def several (r : ℕ) (y : ℝ) (π : Perm (Fin (n+1))) : Prop :=
  ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧ ∀ i, y*(n+1) ≤ ((orbit π (I i)).card:ℝ)
def together (r : ℕ) (y : ℝ) {n : ℕ} : Event (n+1) := fun π u => several r y π ∧ ∀ i, (∑ j ∈ orbit π i, u j) ≠ 0
end Lap
theorem bulk_directional {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 < (partitionFunction v L T n 0).re ∧ (∀ θ, twistedZ v L T n (WithLp.toLp 2 ![1,0,0]) θ = partitionFunction v L T n θ) ∧
    (∀ z θ, (twistedZ v L T n z θ).im = 0 ∧ 0 < (twistedZ v L T n z θ).re ∧
      0 ≤ -T * Real.log ((twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re) ∧
      -T * Real.log ((twistedZ v L T n z θ).re / (partitionFunction v L T n 0).re) ≤
        n / L^2 * ‖z‖^2 * θ^2) ∧ ∀ z, stiffness v L T n z = L^2 * T / (2*n) *
        boseMean v L T n (fun _ u => projected z u^2) ∧ 0 ≤ stiffness v L T n z ∧ stiffness v L T n z ≤ ‖z‖^2 := by sorry
theorem bulk_rigidity (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hc : ∀ r : ℝ, 0 < r → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x})
    (hr : ∀ x, 1 < ‖x‖ → w x = 0) (Θ : ℝ) : ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 → twistBounds v ρ L T n a := by sorry
theorem bulk_diagonal {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x : Space) :
    (densityMatrix v L T n x x).re = (n + 1 : ℝ) / L^3 := by sorry
theorem bulk_maximal {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ _x in cell L, ENNReal.ofReal (‖((1/√(L^3):ℝ) : ℂ)‖^2)) = 1 ∧
    occupation v L T n (fun _ => ((1/√(L^3):ℝ) : ℂ)) = (spatialMoment v L T n 0 : ℂ) ∧
    ∀ ψ : Space → ℂ, Measurable ψ → (∫⁻ x in cell L, ENNReal.ofReal (‖ψ x‖^2)) = 1 →
      ‖occupation v L T n ψ‖ ≤ spatialMoment v L T n 0 := by sorry
theorem bulk_simultaneous (w : Space → ℝ≥0∞) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hb : ∀ x, w x ≤ 1) (hc : ∀ r : ℝ, 0 < r → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x})
    (hr : ∀ x, 1 < ‖x‖ → w x = 0) (Θ : ℝ) : ∃ ρ₀ a d c : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c := by sorry
theorem caps_nonradial : ∃ x y : Space, ‖x‖ = ‖y‖ ∧ clipped x = 0 ∧ clipped y = 1 := by sorry
theorem caps_simultaneous (Θ : ℝ) : ∃ ρ₀ a d c : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := clippedCore ρ
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c := by sorry
theorem bulk_short_range (Θ : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ w : Space → ℝ≥0∞, Measurable w → (∀ x, w (-x) = w x) →
    (∀ x, w x ≤ 1) → (∀ x, 1 < ‖x‖ → w x = 0) → 0 < volume {x : Space | ‖x‖ < r ∧ 0 < w x} →
    ∃ ρ₀ a d c s : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (1/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s := by sorry
theorem bulk_arbitrary {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∃ ρ₀ a d c s : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s := by sorry
theorem bulk_winding_gaussian {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {n : ℕ} (hn : 0 < n) (w : Fin 3 → ℤ) : 0 ≤ windProb v L T n w ∧ windProb v L T n w ≤
      Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2)*T*L^2/(4*n))) * windProb v L T n 0 := by sorry
theorem bulk_winding_cycles {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∃ ρ₀ c C h d r : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < h ∧ 0 < d ∧ 0 < r ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        let B := ρ*L/T
        (∀ m : Fin 3 → ℤ,
          let q := (m 0 : ℝ)^2 + (m 1 : ℝ)^2 + (m 2 : ℝ)^2
          windProb v L T (n+1) m ≤ C / (Real.sqrt B)^3 * Real.exp (-(q/(8*B))) ∧
          (q ≤ h*B → c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) m)) ∧ d/2 ≤ boseMean v L T (n+1) (fun π u =>
          if d*(n+1) ≤ ((orbit π 0).card:ℝ) ∧ ∃ i : Fin 3, r * Real.sqrt B < |((∑ j, u j i : ℤ):ℝ)| then 1 else 0) := by sorry
theorem bulk_sector_events {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∃ ρ₀ d C : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          ∀ E : Set (Fin 3 → ℤ), C/L^3 ≤ sectorMean v L T (n+1) E (fun _ => 1) → sectorCycles v L T n E d := by sorry
theorem bulk_pinned_cycles {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∃ ρ₀ d c h : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < c ∧ 0 < h ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        let B := ρ*L/T
        ∀ m : Fin 3 → ℤ, (m 0 : ℝ)^2 + (m 1 : ℝ)^2 + (m 2 : ℝ)^2 ≤ h*B →
          c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) m ∧ sectorCycles v L T n {m} d := by sorry
theorem bulk_partition_increment {v : Space → ℝ≥0∞} {d T : ℝ} (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (n : ℕ), max 1 (Real.sqrt (1/T)) ≤ L → ((n+2:ℕ):ℝ) ≤ d*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      Z (n+1)/Z (n+2) ≤ Z n/Z (n+1) + C/L^3 := by sorry
theorem bulk_fixed_chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℝ) (n : ℕ), K ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      let Δ := -T * Real.log (Z (n+1)) + T * Real.log (Z n)
      0 < Z n ∧ 0 < Z (n+1) ∧ a*d ≤ Δ ∧ Δ ≤ C*d := by sorry
theorem bulk_fixed_cost {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C H α : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧ 0 < H ∧ 0 < α ∧ α ≤ 1/8 ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n i : ℕ), L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 → H ≤ i*√d → (i:ℝ) ≤ α*d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      let Δ := -T * Real.log (Z n) + T * Real.log (Z (n-i))
      0 < Z n ∧ 0 < Z (n-i) ∧ a*d*i ≤ Δ ∧ Δ ≤ C*d*i := by sorry
theorem bulk_fixed_energy {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 →
      let Z := (partitionFunction v L T n 0).re
      0 < Z ∧ a*d^2*L^3 ≤ -T * Real.log Z ∧ -T * Real.log Z ≤ C*d^2*L^3 := by sorry
theorem bulk_fixed_order {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      0 < (partitionFunction v L T (n+1) 0).re ∧ a*Real.sqrt d/2 ≤ superfluidFraction v L T (n+1) ∧
      twistBounds v d L T n (a*Real.sqrt d) ∧ (∀ x y, (densityMatrix v L T n x y).im = 0 ∧ c*d ≤ (densityMatrix v L T n x y).re ∧
        (densityMatrix v L T n x y).re ≤ (n+1:ℝ)/L^3) ∧
      c/2*(n+1:ℝ) ≤ spatialMoment v L T n 0 ∧ spatialMoment v L T n 0 ≤ n+1 := by sorry
theorem bulk_fixed_simultaneous {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a*Real.sqrt d/2) c (u*Real.sqrt d) ∧ twistBounds v d L T n (a*Real.sqrt d) := by sorry
theorem bulk_fixed_exchange {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a*Real.sqrt d/2) c u ∧ twistBounds v d L T n (a*Real.sqrt d) := by sorry
theorem bulk_fixed_boxes {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧ ∀ H : ℝ, 0 < H → ∃ K : ℝ, 0 < K ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∀ (L : ℝ) (n : ℕ), K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a/2) c u ∧ ∀ z, a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z ∧ ∀ θ, (∀ i, |θ*z i| ≤ Real.pi) →
          min (H*Real.sqrt (strength v*d)*L*T) (a*d*L*‖z‖^2*θ^2) ≤
            -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by sorry
theorem bulk_fixed_uniform {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a/2) c u ∧ twistBounds v d L T n a := by sorry
theorem bulk_fixed_winding {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ ρ₀ c C h d r : ℝ, 0 < ρ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < h ∧ 0 < d ∧ 0 < r ∧ ∀ ρ T, 0 < ρ → ρ ≤ ρ₀ → 0 < T → T ≤ A*ρ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        let B := ρ*L/T
        (∀ m : Fin 3 → ℤ,
          let q := (m 0 : ℝ)^2 + (m 1 : ℝ)^2 + (m 2 : ℝ)^2
          windProb v L T (n+1) m ≤ C / (Real.sqrt B)^3 * Real.exp (-(q/(8*B))) ∧
          (q ≤ h*B → c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) m)) ∧ d/2 ≤ boseMean v L T (n+1) (fun π u =>
          if d*(n+1) ≤ ((orbit π 0).card:ℝ) ∧ ∃ i : Fin 3, r * Real.sqrt B < |((∑ j, u j i : ℤ):ℝ)| then 1 else 0) := by sorry
theorem bulk_fixed_events {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u C : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      ∀ E : Set (Fin 3 → ℤ), C/(Real.sqrt d*L)^3 ≤ sectorMean v L T (n+1) E (fun _ => 1) → sectorCycles v L T n E u := by sorry
theorem bulk_fixed_pinned {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u c h : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < c ∧ 0 < h ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ w : Fin 3 → ℤ, (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2 ≤ h*B →
        c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) w ∧ sectorCycles v L T n {w} u := by sorry
theorem bulk_fixed_points {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let b := Real.sqrt (strength v*d)
      ∀ r : ℝ, 0 ≤ r → r ≤ a*(b*L) → ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ r) →
        c * Real.exp (-(C*(1+d/(b*T)+r^2/(b*L)))) / (Real.sqrt (b*L))^3 ≤ windProb v L T (n+1) w := by sorry
theorem bulk_fixed_log {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2 ≤ a*X*Real.log X → sectorCycles v L T n {w} u := by sorry
theorem bulk_fixed_rare {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u C : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 → ∀ E : Set (Fin 3 → ℤ),
        2 * Real.exp (-(C * (Real.sqrt (strength v*d)*L)^(23/22:ℝ))) ≤
          sectorMean v L T (n+1) E (fun _ => 1) → sectorCycles v L T n E u := by sorry
theorem bulk_fixed_linear {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*X) → sectorCycles v L T n {w} u := by sorry
theorem bulk_cycles_rare (r : ℕ) (hr : 0 < r) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) : ∃ d₀ u C : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 → ∀ E : Set (Fin 3 → ℤ),
        2 * Real.exp (-(C * (Real.sqrt (strength v*d)*L)^(23/22:ℝ))) ≤
          sectorMean v L T (n+1) E (fun _ => 1) → sectorRanks r v L T n E u := by sorry
theorem bulk_cycles_linear (r : ℕ) (hr : 0 < r) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) : ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*X) → sectorRanks r v L T n {w} u := by sorry
theorem bulk_fixed_gaussian {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ r : ℝ, 0 ≤ r → r ≤ a*B → ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ r) → c * Real.exp (-(C*r^2/B)) / (Real.sqrt B)^3 ≤
          windProb v L T (n+1) w := by sorry
theorem bulk_accessible_cycles (r : ℕ) (hr : 0 < r) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) : ∃ d₀ u y a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < y ∧ 0 < a ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let B := d*L/T
      ∀ E : Set (Fin 3 → ℤ), (∃ w ∈ E, ∀ i, |(w i:ℝ)| ≤ a*B) → 0 < sectorMean v L T (n+1) E (fun _ => 1) ∧
        sectorCycles v L T n E u ∧ sectorRanks r v L T n E y := by sorry
theorem bulk_winding_boost {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) {n : ℕ} (hn : 0 < n) (w b : Fin 3 → ℤ) (F : Perm (Fin n) → ℝ) :
    let R := fun u : Fin 3 → ℤ => (u 0 : ℝ)^2 + (u 1 : ℝ)^2 + (u 2 : ℝ)^2
    sectorMean v L T n {w+n • b} F =
      Real.exp (-((R (w+n • b) - R w) * T * L^2 / (4*n))) * sectorMean v L T n {w} F := by sorry
theorem bulk_cycle_speed {v : Space → ℝ≥0∞} {ρ T A : ℝ} (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hA : 0 < A) :
    ∃ q K : ℝ, 0 < q ∧ 1 ≤ K ∧ ∀ (L : ℝ) (n : ℕ), K ≤ L → (n+1:ℝ) ≤ 2*ρ*L^3 →
      Winding.prob v L T (Lap.running (n:=n+1) L q 0) ≤ Real.exp (-(A*L)) := by sorry
theorem bulk_winding_mass {v : Space → ℝ≥0∞} {A : ℝ} (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d → ∃ q : ℝ, 0 < q ∧ ∀ ε : ℝ, 0 < ε → ∃ a K : ℝ, 0 < a ∧ 1 ≤ K ∧
      ∀ (L : ℝ) (n : ℕ), K ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      1-ε ≤ Winding.prob v L T (Lap.carriers (n:=n+1) L q (L*(a*Real.sqrt (d*L/T)))) := by sorry
theorem bulk_boosted_cycles (r : ℕ) (hr : 0 < r) {v : Space → ℝ≥0∞} {A : ℝ} (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ d₀ u y a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < y ∧ 0 < a ∧ ∀ d T H : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d → 0 < H →
    ∃ q K : ℝ, 0 < q ∧ q < K ∧ 1 ≤ K ∧ ∀ (L : ℝ) (n : ℕ), K ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      ∀ w b : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*(d*L/T)) →
      let t := w+(n+1) • b
      let P := windProb v L T (n+1) t
      0 < P ∧ sectorCycles v L T n {t} u ∧ sectorRanks r v L T n {t} y ∧
        Winding.prob v L T (Winding.slice (n:=n+1) t (Lap.running L q b)) ≤ Real.exp (-(H*L))*P ∧ (b ≠ 0 → (y-Real.exp (-(H*L)))*P ≤
          Winding.prob v L T (Winding.slice (n:=n+1) t (Lap.together r y))) := by sorry
theorem bulk_normal {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {ρ T R : ℝ} (hρ : 0 < ρ) (hTpos : 0 < T) (hR : 0 < R)
    (hq : insertionCost v ρ T R < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n + 1 : ℕ) : ℝ) ≤ R * ρ * L^3 → 0 < (partitionFunction v L T (n + 1) 0).re ∧
        0 ≤ superfluidFraction v L T (n + 1) ∧ superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧ 0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by sorry
theorem bulk_dilute {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < δ → (1+ε)*idealTemperature ρ ≤ T → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), max 1 (Real.sqrt (1/T)) ≤ L → ((n + 1 : ℕ) : ℝ) ≤ (1+ε) * ρ * L^3 →
        0 < (partitionFunction v L T (n + 1) 0).re ∧ 0 ≤ superfluidFraction v L T (n + 1) ∧
        superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
        ∀ x z : Space, (densityMatrix v L T n x (x + z)).im = 0 ∧ 0 ≤ (densityMatrix v L T n x (x + z)).re ∧
          (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by sorry
theorem bulk_uniform_normal {ε : ℝ} (hε : 0 < ε) : ∃ δ C c B b : ℝ, ∃ D : ℕ → ℝ,
      0 < δ ∧ 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < b ∧ (∀ k, 0 < D k) ∧ ∀ v : Space → ℝ≥0∞, IsRepulsive v →
      ∀ ρ T, 0 < ρ → ρ * strength v ^ 3 ≤ δ → (1+ε)*idealTemperature ρ ≤ T → ∀ (n : ℕ) (L : ℝ), 1 ≤ Real.sqrt T * L →
        ((n+1:ℕ):ℝ) ≤ (1+ε)*ρ*L^3 → normalBounds v L T n C c B b D := by sorry
theorem bulk_two_phases {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ε : ℝ, 0 < ε → ∃ ρ₀ a d c s C h B b : ℝ, ∃ D : ℕ → ℝ,
      1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧ 0 < C ∧ 0 < h ∧ 0 < B ∧ 0 < b ∧ (∀ k, 0 < D k) ∧
      ∀ ρ ≥ ρ₀, let v := fun x => ENNReal.ofReal (g/ρ) * w x
      (∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
          orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s) ∧ ∀ T, (1+ε)*idealTemperature ρ ≤ T →
        ∀ (n : ℕ) (L : ℝ), 1 ≤ Real.sqrt T * L → ((n+1:ℕ):ℝ) ≤ (1+ε)*ρ*L^3 → normalBounds v L T n C h B b D := by sorry
theorem bulk_pair_identity {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    pairProbability v L T n = tagMean v L T n (fun k => ((k-1:ℕ) : ℝ)) / n := by sorry
theorem bulk_normal_cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < δ → (1+ε)*idealTemperature ρ ≤ T → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), max 1 (Real.sqrt (1/T)) ≤ L → ρ/2 * L^3 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ (1+ε) * ρ * L^3 →
        tagMean v L T n (fun k => Real.exp (c*k)) ≤ C ∧ pairProbability v L T n ≤ C / c / n ∧
        ∀ d : ℕ, (d : ℝ) * Real.exp (c * d) * boseMean v L T (n+1)
          (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1 : ℕ) : ℝ) * C := by sorry
theorem bulk_activity {x : ℝ} (hx : 0 < x) : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (z = 1 ↔ critical ≤ x) ∧
    (∑' i : ℕ, vacuum (i+1) * z^(i+1)) = min x critical ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ → |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      let Z := fun k => (partitionFunction v L T k 0).re
      |Z n / Z (n+1) - z| ≤ ε ∧ |Real.log (Z n / Z (n+1)) - Real.log z| ≤ ε ∧
      ∑ i ∈ Finset.range B, |tagMean v L T n (fun j => if j = i+1 then 1 else 0) -
          vacuum (i+1) * z^(i+1)/x| ≤ ε := by sorry
theorem bulk_cycle_tail {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) : ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ → |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      |tagMean v L T n (fun k => if B < k then 1 else 0) - (1-min x critical/x)| ≤ ε := by sorry
theorem bulk_cycle_concentration {x : ℝ} (hx : 0 < x) : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (z = 1 ↔ critical ≤ x) ∧
    (∑' i : ℕ, vacuum (i+1) * z^(i+1)) = min x critical ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ → |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      boseMean v L T (n+1) (fun π _ =>
        if ε ≤ ∑ i ∈ Finset.range B, |(∑ a, if (orbit π a).card = i+1 then (1:ℝ) else 0) /
          ((n+1:ℕ):ℝ) - vacuum (i+1) * z^(i+1)/x| then 1 else 0)
        ≤ Real.exp (-c*((n+1:ℕ):ℝ)) := by sorry
theorem bulk_pair_upper {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 → pairProbability v L T n ≤ 1/2+ε := by sorry
theorem bulk_fixed_pair_upper {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
    0 < T → T ≤ A*d → K ≤ d*L^3 → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 → pairProbability v L T n ≤ 1/2+ε := by sorry
theorem bulk_cycle_convex {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 → ∀ f : ℝ → ℝ, f 0 = 0 →
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ f y - f x ∧ f y - f x ≤ y-x) → ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t) →
      tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ))) ≤ (∫ t in (0:ℝ)..1, f t) + ε := by sorry
theorem bulk_cycle_moments (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L → D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    tagMean v L T n (fun j => ((j:ℝ)/((n+1:ℕ):ℝ))^k) ≤ 1/((k:ℝ)+1)+ε := by sorry
theorem bulk_cycle_excess {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
    tagMean v L T n (fun k => max 0 ((k:ℝ)/((n+1:ℕ):ℝ)-z)) ≤ (1-z)^2/2+ε := by sorry
theorem bulk_uniform_pressure {D ε : ℝ} (_hD : 0 < D) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ (v w : Space → ℝ≥0∞) (L T : ℝ) (m n : ℕ),
    IsRepulsive v → IsRepulsive w → 0 < T → K ≤ Real.sqrt T*L →
    Real.sqrt T * strength v ≤ δ → Real.sqrt T * strength w ≤ δ → m ≤ n → (n:ℝ) ≤ D*(Real.sqrt T*L)^3 →
    let G := fun j => Real.log (partitionFunction v L T j 0).re - Real.log (partitionFunction w L T j 0).re
    |G n - G m| ≤ ε * ((n:ℝ)-m) := by sorry
theorem bulk_cycle_envelope {ε : ℝ} (he : 0 < ε) : ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    ∀ f : ℝ → ℝ, f 0 = 0 → (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ f y - f x ∧ f y - f x ≤ y-x) →
      ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t) →
      tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ))) ≤ (∫ t in (0:ℝ)..r, f t) + ε := by sorry
theorem bulk_moment_envelope {ε : ℝ} (he : 0 < ε) (k : ℕ) (hk : 0 < k) :
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    tagMean v L T n (fun j => ((j:ℝ)/((n+1:ℕ):ℝ))^k) ≤ r^(k+1)/(k+1) + ε := by sorry
theorem bulk_excess_envelope {ε : ℝ} (he : 0 < ε) : ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    ∀ z : ℝ, 0 ≤ z → tagMean v L T n (fun j => max 0 ((j:ℝ)/((n+1:ℕ):ℝ)-z)) ≤ (max 0 (r-z))^2/2 + ε := by sorry
theorem bulk_pair_envelope {ε : ℝ} (he : 0 < ε) : ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ),
    IsRepulsive v → 0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical * (Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    pairProbability v L T n ≤ r^2/2 + ε := by sorry
theorem bulk_fixed_pair_limit {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      |pairProbability v L T n - 1/2| ≤ ε := by sorry
theorem bulk_fixed_tag_limit {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |tagMean v L T n (fun j => if z < (j:ℝ)/((n+1:ℕ):ℝ) then 1 else 0) - (1-z)| ≤ ε := by sorry
theorem bulk_fixed_ewens (k : ℕ) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : (Fin k → Fin k → Prop) → ℝ, (∀ R, 0 ≤ F R ∧ F R ≤ 1) → |boseMean v L T (n+1) (fun π _ =>
        (∑ s : Fin k → Fin (n+1), F (fun a b => π.SameCycle (s a) (s b))) / ((n+1:ℕ):ℝ)^k)
        - (∑ σ : Perm (Fin k), F σ.SameCycle) / (k.factorial:ℝ)| ≤ ε := by sorry
def sortedFractions {ι : Type} (w : ι → ℝ) (j : ℕ) := sSup (insert 0 {r : ℝ |
  ∃ S : Finset ι, j < S.card ∧ ∀ i ∈ S, r ≤ w i})
def cycleFractions {n : ℕ} (π : Perm (Fin n)) := sortedFractions (fun C : Finset (Fin n) =>
  ((Finset.univ.filter (fun i => orbit π i = C)).card:ℝ) / n)
def stickFractions (u : ℕ → unitInterval) := sortedFractions (fun j : ℕ =>
  (u j:ℝ) * ∏ i ∈ Finset.range j, (1-(u i:ℝ)))
def stickLaw := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
theorem bulk_fixed_poisson_dirichlet {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : (∀ᵐ u ∂stickLaw, (∑' i, stickFractions u i) = 1) ∧
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) → (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) →
      |boseMean v L T (n+1) (fun π _ => F (cycleFractions π)) - (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by sorry
theorem bulk_fixed_joint_ranks {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : (Fin 3 → ℤ) → (ℕ → ℝ) → ℝ, (∀ w x, 0 ≤ F w x ∧ F w x ≤ 1) →
      (∀ w x y, Summable (fun i => |x i - y i|) → |F w x - F w y| ≤ ∑' i, |x i - y i|) →
      |boseMean v L T (n+1) (fun π u => F (∑ i, u i) (cycleFractions π)) -
        boseMean v L T (n+1) (fun _ u => ∫ a, F (∑ i, u i) (stickFractions a) ∂stickLaw)| ≤ ε := by sorry
theorem bulk_fixed_response_cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) : ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L → d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ z : Space, ‖z‖ = 1 → 0 < stiffness v L T (n+1) z ∧ ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) → |L^2*T/(2*((n+1:ℕ):ℝ)) * boseMean v L T (n+1)
        (fun π u => projected z u ^ 2 * F (cycleFractions π)) / stiffness v L T (n+1) z -
        (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by sorry
theorem bulk_fixed_pinned_pair_limit {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A H ε : ℝ} (hA : 0 < A) (hH : 0 < H) (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ H*Real.sqrt (d*L/T)) → 0 < windProb v L T (n+1) w ∧ |sectorMean v L T (n+1) {w} (fun π =>
        (∑ i, (((orbit π i).card - 1 : ℕ) : ℝ)) / (((n+1:ℕ):ℝ) * n)) / windProb v L T (n+1) w - 1/2| ≤ ε := by sorry
theorem bulk_fixed_pinned_ranks {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A H ε : ℝ} (hA : 0 < A) (hH : 0 < H) (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ H*Real.sqrt (d*L/T)) → 0 < windProb v L T (n+1) w ∧
      ∀ F : (ℕ → ℝ) → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) → (∀ x y, Summable (fun i => |x i - y i|) → |F x - F y| ≤ ∑' i, |x i - y i|) →
      |sectorMean v L T (n+1) {w} (fun π => F (cycleFractions π)) / windProb v L T (n+1) w -
        (∫ u, F (stickFractions u) ∂stickLaw)| ≤ ε := by sorry
theorem bulk_thermal_chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {d T : ℝ} (hd : 0 < d) (hT : 0 < T) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (∑' i : ℕ, vacuum (i+1)*z^(i+1)) = min (d/(Real.sqrt T)^3) critical ∧
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ((n+1:ℕ):ℝ) ≤ d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      0 < Z n ∧ 0 < Z (n+1) ∧ T*Real.log (Z n/Z (n+1)) ≤ T*Real.log z + 2*d*strength v + ε := by sorry
theorem bulk_local_short_cycles {ε C r : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Space → ℝ≥0∞) (d T : ℝ) (B : ℕ),
      IsRepulsive v → 0 < strength v → 0 < d → 0 < T → critical * (Real.sqrt T)^3 ≤ d →
      d * strength v ^3 ≤ δ → 4*(3+r)*(d*strength v/T)*B ≤ C + Real.log B →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (N : ℕ), L₀ ≤ L → (N:ℝ) ≤ d*L^3 →
      ∀ f : Space → ℝ, Measurable f → (∀ x u, f (x+period L u) = f x) → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      let V := (∫⁻ x in cell L, ENNReal.ofReal (f x)).toReal
      ∀ a : ℝ, ((N ! : ℝ)⁻¹ * ∑ π : Perm (Fin N), ∑' u : Fin N → Fin 3 → ℤ,
        ∫ X in {X : Fin N → Space | ∀ i, X i ∈ cell L}, if a ≤ ∑ i, (if (orbit π i).card ≤ B then f (X i) else 0) then
            planeKernel v L (1/T) X (fun i => X (π i) + period L (u i)) else 0) / (partitionFunction v L T N 0).re ≤
        Real.exp (r*(d*strength v/T)*(V*(critical * (Real.sqrt T)^3 + ε*d)-a)) := by sorry
theorem bulk_short_cycles {ε C r : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Space → ℝ≥0∞) (d T : ℝ) (B : ℕ),
      IsRepulsive v → 0 < strength v → 0 < d → 0 < T → critical * (Real.sqrt T)^3 ≤ d →
      d * strength v ^3 ≤ δ → 4*(3+r)*(d*strength v/T)*B ≤ C + Real.log B →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (N : ℕ), L₀ ≤ L → (N:ℝ) ≤ d*L^3 → boseMean v L T N (fun π _ =>
        if (critical*(Real.sqrt T)^3 + ε*d)*L^3 ≤ ∑ i, (if (orbit π i).card ≤ B then (1:ℝ) else 0)
        then 1 else 0) ≤ Real.exp (-(r*ε/2)*(d*strength v/T)*(d*L^3)) := by sorry
theorem bulk_occupation_source {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : 0 ≤ s) (n : ℕ) :
    Real.exp (s*spatialMoment v L T n 0) * (partitionFunction v L T (n+1) 0).re ≤
      ∑ k ∈ Finset.range (n+1+1), Real.exp (s*k) * (partitionFunction 0 L T (n+1-k) 0).re := by sorry
theorem bulk_occupation_envelope {ε : ℝ} (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    let r := max 0 (1 - critical*(Real.sqrt T*L)^3 / ((n+1:ℕ):ℝ))
    spatialMoment v L T n 0 ≤ (r+ε)*((n+1:ℕ):ℝ) := by sorry
theorem bulk_chain_loss {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ a : ℝ, 0 < a ∧ ∀ (L T : ℝ) (n j : ℕ) (x y : Space), 0 < L → 0 < T → T ≤ 1 →
      let Z := fun k => (partitionFunction v L T k 0).re
      Z (n+2*j+1) * (densityMatrix v L T (n+2*j) x y).re ≤
        (∑ i ∈ Finset.range (2*j), (∑' u, heat (((i+1:ℕ):ℝ)*(1/T)) (y-x+period L u)) * Z (n+2*j-i)) +
        Real.exp (-a*√T*j) * (Z (n+1) * ((n+1:ℝ)/L^3)) := by sorry
theorem bulk_excess_chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : ∃ a : ℝ, 0 < a ∧ ∀ (d D T : ℝ), 0 < d → d ≤ D → 0 < T → T ≤ 1 →
      critical * (Real.sqrt T)^3 ≤ (1-ε)*d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ D*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      0 < Z n ∧ 0 < Z (n+1) ∧ a*(Real.sqrt T)^3 ≤ T*Real.log (Z n/Z (n+1)) := by sorry
theorem bulk_density_return {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ (d L T : ℝ) (n k : ℕ), 0 < d → d ≤ 1 → 0 < L → 0 < T →
    Real.sqrt (1/T) ≤ L → 32 ≤ d*(1/T)*Real.sqrt (1/T) → 1 ≤ k*(d*(1/T)) → d*L^3 ≤ ((n+k+1:ℕ):ℝ) →
    let Z := fun m => (partitionFunction v L T m 0).re
    (1+b)*(Z (n+k+1)*(((n+k+1:ℕ):ℝ)/L^3)) ≤
      2*(∑ i ∈ Finset.range k, (∑' u, heat (((i+1:ℕ):ℝ)*(1/T)) (period L u))*Z (n+k-i)) +
      Z (n+1)*((n+1:ℝ)/L^3) := by sorry
theorem bulk_uniform_chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ d₀ a : ℝ, 0 < d₀ ∧ 0 < a ∧ ∀ d D T η : ℝ, 0 < d → d ≤ D → D ≤ d₀ → 0 < T → 0 < η →
      critical*(Real.sqrt T)^3 ≤ (1-ε)*d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ D*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      let ρ := ((n+1:ℕ):ℝ)/L^3
      0 < Z n ∧ 0 < Z (n+1) ∧ a*ρ ≤ T*Real.log (Z n/Z (n+1)) ∧ T*Real.log (Z n/Z (n+1)) ≤ (2*strength v+η)*ρ := by sorry
theorem bulk_local_density {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {c : ℝ} (hc : 0 < c) :
    ∃ b A R : ℝ, 1 ≤ b ∧ 0 < A ∧ 0 < R ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
    critical*(√T)^3 ≤ d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ) (s : ℝ), L₀ ≤ L →
    (n:ℝ) ≤ d*L^3 → A ≤ s*√d → ∀ (ν : Measure Space) [IsFiniteMeasure ν] (f : Space → ℝ),
    Measurable f → (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
    (∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, if torusNorm L (p-z) < s then (1 : ℝ≥0∞) else 0 ∂ν) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ENNReal.ofReal (Real.exp (c*d/T*∑ i, f (X i))) *
      ∑ π : Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (u i)))) ≤
      ENNReal.ofReal (Real.exp (c*d/T*(R*d*s^3*(ν Set.univ).toReal))) *
        ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_local_lower {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b d₀ θ δ u B : ℝ, 1 ≤ b ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < δ ∧ 0 < u ∧ 0 < B ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → b*d ≤ T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (f : Space → ℝ), L₀ ≤ L →
    d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 → Measurable f → (∀ j, Metric.ball (O j) (B/√d) ⊆ cell L) →
    (∀ p, (∑ j, if torusNorm L (p-O j) < B/√d then (1:ℝ) else 0) ≤ f p) → (∀ p, f p ≤ 1) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (-(δ*d/T)*∑ i, f (X i))) * ∑ π : Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(δ*d/T*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_local_packing {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A ε : ℝ, H ≤ A → 0 < ε →
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → B*d ≤ 1 → B*d ≤ T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ δ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    let N := fun (X : Fin n → Space) j => ∑ i, if torusNorm L (X i-O j) < 2*R then (1:ℝ) else 0
    let M := fun (X : Fin n → Space) j => Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) =>
      if ∀ i ∈ S, torusNorm L (X i-O j) < 2*R ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
      then (S.card:ℝ) else 0)
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (d*strength v/T/2*((∑ j, N X j) - ∑ j, M X j))) *
      ∑ π : Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (d*strength v/T/2*(ε*(m*(d*R^3))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_local_long_packing {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B d₀ θ ζ A u c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → 16*(d*strength v/T)*k ≤ C + Real.log k →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ ζ →
    let R := A/√d
    b ≤ 2*R → (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) → (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), m*u/√d ≤ S.card ∧ ∀ i ∈ S, k < (orbit π i).card ∧
        (∃ j, torusNorm L (X i-O j) < 2*R) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T)*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
open Classical in
theorem bulk_local_segments {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → 0 < k → k*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 8*R then (1:ℝ≥0∞) else 0) ≤ 1) → (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), x*(m/√d) ≤ S.card ∧ (∀ i ∈ S, k < (orbit π i).card ∧ (∃ j, torusNorm L (X i-O j) < 2*R) ∧
          torusNorm L (X ((π^k) i)-X i) < s/√d ∧ ∀ l ∈ S, i ≠ l →
            b ≤ torusNorm L (X l-X i) ∧ b ≤ torusNorm L (X ((π^k) l)-X ((π^k) i))) ∧
        ∃ U ⊆ S, S.card ≤ (2*k+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k → t ≤ k → (π^r) i = (π^t) l → i = l ∧ r = t
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T*(m/√d))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
open Classical in
theorem bulk_confined_segments {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → (k+1:ℕ)*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 8*R then (1:ℝ≥0∞) else 0) ≤ 1) → (∀ j, Metric.ball (O j) R ⊆ cell L) →
    ∀ j : ℕ, (n ! : ℝ≥0∞)⁻¹ * (∑ π : Perm (Fin n), ∫⁻ X : Fin (j+1) → Fin n → Space,
      (if ∃ S : Finset (Fin n), x*(m/√d) ≤ S.card ∧ (∀ i ∈ S, k+1 < (orbit π i).card ∧ (∃ l, torusNorm L (X 0 i-O l) < 2*R) ∧
          torusNorm L (X 0 ((π^(k+1)) i)-X 0 i) < s/√d ∧ (∀ r : Fin (k+1), ∀ u, torusNorm L (X u ((π^r.val) i)-X 0 i) ≤ s/√d) ∧
          ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X 0 l-X 0 i) ∧ b ≤ torusNorm L (X 0 ((π^(k+1)) l)-X 0 ((π^(k+1)) i))) ∧
        ∃ U ⊆ S, S.card ≤ (2*(k+1)+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k+1 → t ≤ k+1 → (π^r) i = (π^t) l → i = l ∧ r = t
        then 0 else 1) * ∏ u : Fin (j+1), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L ((1/T)/(j+1)) (X u) (fun i =>
          (if h : u.val+1 < j+1 then X ⟨u.val+1,h⟩ i else X 0 (π i)) + period L (w i)))
      ∂Measure.pi fun _ => Measure.pi fun _ => volume.restrict (cell L)) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T*(m/√d))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_thermal_cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
    let x := η*√d
    x^2/2 ≤ pairProbability v L T n ∧ x ≤ tagMean v L T n (fun i => if x*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    x ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, x*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by sorry
theorem bulk_uniform_thermal_cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
    η^2/2 ≤ pairProbability v L T n ∧ η ≤ tagMean v L T n (fun i => if η*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    η ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, η*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by sorry
theorem bulk_thermal_stiffness {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ C : ℝ, 0 < C → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ →
    0 < T → (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
    d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 → twistBounds v d L T n (C*T/√d) := by sorry
theorem bulk_thermal_condensation {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
    d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 → η*((n:ℝ)+1) ≤ spatialMoment v L T n 0 := by sorry
theorem bulk_uniform_thermal_stiffness {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ a b η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < a ∧ 0 < b ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
    a/2 ≤ superfluidFraction v L T (n+1) ∧ twistBounds v d L T n a ∧
    b*((n:ℝ)+1) ≤ spatialMoment v L T n 0 ∧ η^2/2 ≤ pairProbability v L T n ∧
    η ≤ tagMean v L T n (fun i => if η*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    η ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, η*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by sorry
open Filter Topology
def thermodynamic (ρ : ℝ) : Filter (ℝ × ℕ) :=
  comap Prod.fst atTop ⊓ comap (fun p => ((p.2+1:ℕ):ℝ)/p.1^3) (𝓝 ρ)
def helicityValues (v : Space → ℝ≥0∞) (T : ℝ) (p : ℝ × ℕ) : Set ℝ :=
  {y | ∃ z : Space, ‖z‖^2 = 1 ∧ y = T/p.1 * boseMean v p.1 T (p.2+1) (fun _ u => projected z u ^ 2)}
def lowerHelicity (v : Space → ℝ≥0∞) (ρ T : ℝ) :=
  liminf (fun p => sInf (helicityValues v T p)) (thermodynamic ρ)
def upperHelicity (v : Space → ℝ≥0∞) (ρ T : ℝ) :=
  limsup (fun p => sSup (helicityValues v T p)) (thermodynamic ρ)
def lowerBoundary (v : Space → ℝ≥0∞) (ρ : ℝ) :=
  sInf {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0}
def upperBoundary (v : Space → ℝ≥0∞) (ρ : ℝ) :=
  sSup {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T}
theorem bulk_critical_packing {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A ε : ℝ, H ≤ A → 0 < ε →
    ∃ d₀ δ : ℝ, 0 < d₀ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ 1 → B*d ≤ T → critical*(√T)^3 ≤ d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ δ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    let N := fun (X : Fin n → Space) j => ∑ i, if torusNorm L (X i-O j) < 2*R then (1:ℝ) else 0
    let M := fun (X : Fin n → Space) j => Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) =>
      if ∀ i ∈ S, torusNorm L (X i-O j) < 2*R ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
      then (S.card:ℝ) else 0)
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (d*strength v/T/2*((∑ j, N X j) - ∑ j, M X j))) *
      ∑ π : Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (d*strength v/T/2*(ε*(m*(d*R^3))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_near_ideal_long_packing {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε θ : ℝ} (he : 0 < ε) (he' : ε < 1) (hθ : 0 < θ) :
    let Δ := 1 - (1-ε)^(3/2:ℝ)
    ∃ d₀ ζ A u c δ : ℝ, 0 < d₀ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧ 0 < δ ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → 0 < T → θ*d ≤ (√T)^3 → T ≤ (1-ε)*idealTemperature d →
    1 ≤ k → (k:ℝ)*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → |(n:ℝ)/(d*L^3)-1| ≤ Δ/8 → 0 < m → 0 < b → d*b^3 ≤ ζ →
    let R := A/√d
    b ≤ 2*R → (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), m*u/√d ≤ S.card ∧ ∀ i ∈ S, k < (orbit π i).card ∧
        (∃ j, torusNorm L (X i-O j) < 2*R) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T)*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by sorry
theorem bulk_near_ideal_stiffness {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let Δ := 1 - (1-ε)^(3/2:ℝ)
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ T : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < T → T ≤ (1-ε)*idealTemperature ρ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → |((n+1:ℕ):ℝ)/(ρ*L^3)-1| ≤ Δ/8 →
    c ≤ superfluidFraction v L T (n+1) ∧ twistBounds v ρ L T n (2*c) ∧
    ∀ z : Space, let Y := T/L * boseMean v L T (n+1) (fun _ u => projected z u ^ 2)
      c*ρ*‖z‖^2 ≤ Y ∧ Y = 2*(((n+1:ℕ):ℝ)/L^3)*stiffness v L T (n+1) z ∧ Y ≤ 2*(((n+1:ℕ):ℝ)/L^3)*‖z‖^2 := by sorry
theorem bulk_helicity_envelopes {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    (∀ ρ T : ℝ, 0 < ρ → 0 < T → 0 ≤ lowerHelicity v ρ T ∧ lowerHelicity v ρ T ≤ upperHelicity v ρ T ∧
      upperHelicity v ρ T ≤ 2*ρ) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ T : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < T →
      (T ≤ (1-ε)*idealTemperature ρ → c*ρ ≤ lowerHelicity v ρ T) ∧
      ((1+ε)*idealTemperature ρ ≤ T → lowerHelicity v ρ T = 0 ∧ upperHelicity v ρ T = 0) := by sorry
theorem bulk_dilute_boundaries {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0}.Nonempty ∧ {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T}.Nonempty ∧
      BddBelow {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0} ∧ BddAbove {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T} ∧
      0 < lowerBoundary v ρ ∧ (1-ε)*idealTemperature ρ ≤ lowerBoundary v ρ ∧
      lowerBoundary v ρ ≤ upperBoundary v ρ ∧ upperBoundary v ρ ≤ (1+ε)*idealTemperature ρ) ∧
    Tendsto (fun ρ => lowerBoundary v ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ => upperBoundary v ρ / idealTemperature ρ) (𝓝[>] 0) (𝓝 1) := by sorry
end Bulk
