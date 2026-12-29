module

public import Bulk.RejectionChoice

/-! # Expanding the product of the counts at prescribed sites -/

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


variable {S S₀ : Finset Point} {T₁ : Paths n j → Point → Finset (Fin n)}

def mult (S : Finset Point) (X₀ : Point → Finset (Fin n)) :=
  ∏ z ∈ S, ((X₀ z).card:ℝ≥0∞)

lemma total (v : Space → ℝ≥0∞) (L h r s H b D : ℝ) (l k : ℕ)
    (W I : Finset (Fin n)) (π : Perm (Fin n)) (S : Finset Point)
    (T₁ : Paths n j → Point → Finset (Fin n)) (P : Paths n j) :
    mult S (T₁ P) * Side.parcel v L h r s H b D l k W I π P =
      ∑ w : S → Fin n, restrict v L h l π (draws L h r s H b D k W I π S T₁ w) P := by
  rw [mult,ways]
  refine sum_congr rfl fun w _ => ?_
  by_cases hx : Peak L h r s H b D k W π P I <;> simp [Side.parcel,restrict,draws,hx]

lemma sum_integral (hv : Measurable v) (L h r s H b D : ℝ) (l k : ℕ)
    (W I : Finset (Fin n)) (π : Perm (Fin n)) (S : Finset Point)
    (hm : ∀ z i, MeasurableSet {P | i ∈ T₁ P z}) :
    (∫⁻ P, mult S (T₁ P) * Side.parcel v L h r s H b D l k W I π P ∂Law L n j) =
      ∑ w : S → Fin n, ∫⁻ P, restrict v L h l π (draws L h r s H b D k W I π S T₁ w) P
        ∂Law L n j := by
  simp_rw [total]
  exact lintegral_finsetSum _ fun w _ => restrict_meas hv L h l π (draws_meas _ _ _ _ _ _ _ _ _ _ _ _ w hm)

lemma moment (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q)
    (hd : 0 ≤ D) (hr : r ≤ L) (ht : u ≤ s*√(duration h a))
    (hs : Sites L B t S₀ O) (hS : S ⊆ S₀) (l : ℕ) (W I : Finset (Fin n)) (π : Perm (Fin n)) :
    let X₀ := lost (j:=j) L h B r u H b D ε O k W I π
    let Y₀ := allRows (j:=j) L B O I
    let Z₀ := Side.parcel (j:=j) v L h r s H b D l k W I π
    (∫⁻ P, mult S (X₀ P) * Z₀ P ∂Law L n j) ≤ ENNReal.ofReal (2*ξ)^S.card *
      ∫⁻ P, mult S (Y₀ P) * Z₀ P ∂Law L n j := by
  intro X₀ Y₀ Z₀
  have hx (z i) : MeasurableSet {P | i ∈ X₀ P z} := waste_meas ..
  have hy (z i) : MeasurableSet {P | i ∈ Y₀ P z} := pool_meas ..
  rw [sum_integral F.meas L h r s H b D l k W I π S hx,
    sum_integral F.meas L h r s H b D l k W I π S hy,mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hh : ∃ P, draws L h r s H b D k W I π S X₀ w P
  · obtain ⟨P,hP⟩ := hh
    have hb := (rows_comparison F.toFit ht O ε W I π B b D S w).bound F hd hr l
      (draws_meas L h r s H b D k W I π S w hx) (draws_meas L h r s H b D k W I π S w hy)
    rw [card_image_of_injective _ (distinct hs hS hP),card_univ,Fintype.card_coe] at hb
    exact hb
  push Not at hh
  simp only [restrict,ite_eq_right (hh _),lintegral_zero,zero_le]

end Bulk.Rejection
