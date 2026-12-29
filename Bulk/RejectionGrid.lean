module

public import Bulk.RejectionExcess

/-! # Exponential cost for a set of simultaneous shortages due to screening -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


open Walk
variable {S S₀ : Finset Point} {γ : ℝ}

lemma factor (hξ : 0 < ξ) (hc : 2*ξ*D ≤ (c:ℝ)*γ) :
    ENNReal.ofReal (2*ξ)*ENNReal.ofReal D ≤ (c:ℝ≥0∞)*ENNReal.ofReal γ := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hc

lemma bound (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q)
    (hd : 0 ≤ D) (hr : r ≤ L) (ht : u ≤ s*√(duration h a))
    (hs : Sites L B t S₀ O) (hb : 45*B ≤ r) (hS : S ⊆ S₀)
    (hc : 0 < c) (hγ : 2*ξ*D ≤ (c:ℝ)*γ)
    (l : ℕ) (W I : Finset (Fin n)) (π : Perm (Fin n)) :
    let Z₀ := Side.parcel (j:=j) v L h r s H b D l k W I π
    (∫⁻ P, Loss (excess L h B r s u H b D ε c k O) S W π P * Z₀ P ∂Law L n j) ≤
      (ENNReal.ofReal γ)^S.card * ∫⁻ P, Z₀ P ∂Law L n j := by
  intro Z₀
  have hf : (c:ℝ≥0∞)^S.card ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top c)
  have hp : (c:ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hp) hf).mp
  rw [← lintegral_const_mul' _ _ hf]
  refine le_trans (lintegral_mono fun P => debit_le v L h B r s u H b D ε c l k O W I π P S)
    ((moment F hd hr ht hs hS l W I π).trans ?_)
  have hu := lintegral_mono (μ:=Law L n j) fun P => supply_le (b:=b) F.toFit hd hb l O W I π P S
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hu
  refine le_trans (mul_le_mul_right hu _) ?_
  rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
  exact mul_le_mul_left (pow_le_pow_left' (factor F.rare hγ) _) _

theorem grid (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q)
    (hd : 0 ≤ D) (hr : r ≤ L) (ht : u ≤ s*√(duration h a))
    (hs : Sites L B t S₀ O) (hb : 45*B ≤ r) (hS : S ⊆ S₀)
    (hc : 0 < c) (hγ : 2*ξ*D ≤ (c:ℝ)*γ) (l : ℕ) (W : Finset (Fin n)) :
    Anchor.grid v L h l n j (Loss (excess L h B r s u H b D ε c k O) S W) ≤
      (ENNReal.ofReal γ)^S.card * Anchor.grid v L h l n j (fun _ _ => 1) := by
  have h₁ := Side.partition (j:=j) F.meas L F.step r s H b D l k W
    ((excess_meas L h B r s u H b D ε c k O).miss S W)
  have h₂ := Side.partition (j:=j) F.meas L F.step r s H b D l k W (F:=fun _ _ => 1)
    (fun _ => measurable_const)
  unfold Law at h₁ h₂
  rw [Anchor.grid,Anchor.grid,← h₁,← h₂,mul_left_comm (ENNReal.ofReal γ^S.card)]
  apply mul_le_mul_right
  simp only [Side.sumAll,one_mul,mul_sum]
  exact sum_le_sum fun I _ => sum_le_sum fun π _ => bound F hd hr ht hs hb hS hc hγ l W I π

end Bulk.Rejection
