module

public import Bulk.FairwayIntegral

/-! # Uniformity in mesh-dependent tests on a deleted path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

def gap (A B : Inlet.Map n) : Inlet.Map n := fun P Q => A P Q - B P Q

lemma gap_zero (_hL : 0 < L) {A : ℕ → Inlet.Map (1+p)} {B : Inlet.Map (1+p)}
    (ha : ∀ j, Measurable (Function.uncurry (A j))) (hb : Measurable (Function.uncurry B))
    (hh : ∀ j P Q, A j P Q ≤ V) (hf : V ≠ ∞)
    (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) (hu : U ≠ ∞) :
    Tendsto (fun j => sumPay L p (fun _ _ => U) (gap (A j) B)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (box L) := RareArms.isFiniteMeasure_cell L
  have hg (τ : Perm (Fin (1+p))) :
      Tendsto (fun j => pay L (fun _ _ => U) τ (gap (A j) B)) atTop (𝓝 0) := by
    let F (j : ℕ) (P : Vec Space 1) (Q : Vec Space (1+p)) :=
      U * gap (A j) B Q (Harbor.ends P Q ∘ τ)
    have hm (j) : Measurable (Function.uncurry (F j)) := measurable_const.mul
      ((apply₂ (ha j) measurable_snd (dest_meas τ)).sub
        (apply₂ hb measurable_snd (dest_meas τ)))
    have hm' (j P Q) : F j P Q ≤ U * V :=
      mul_le_mul_right (le_trans tsub_le_self (hh j _ _)) _
    have hl (P : Vec Space 1) (Q : Vec Space (1+p)) :
        Tendsto (fun j => F j P Q) atTop (𝓝 0) := by
      let R := Harbor.ends P Q ∘ τ
      have h := hc Q R
      have ht : B Q R ≠ ∞ := ne_top_of_le_ne_top hf (le_of_tendsto h (.of_forall fun j => hh j _ _))
      have hd := ENNReal.Tendsto.sub h (tendsto_const_nhds (x:=B Q R)) (Or.inr ht)
      rw [tsub_self] at hd
      simpa only [mul_zero,F,gap,R] using ENNReal.Tendsto.const_mul (a:=U) hd (Or.inr hu)
    have hw := Anchor.twice_dct (ν:=Measure.pi fun _ => box L) (μ:=Measure.pi fun _ => box L)
      (f:=F) (g:=fun _ _ => 0) hm hm' (ENNReal.mul_ne_top hu hf) hl
    simp only [lintegral_zero] at hw
    exact hw
  have hs := tendsto_finsetSum univ (fun τ _ => hg τ)
  simp only [sum_const_zero] at hs
  have hz : (p ! : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast p.factorial_ne_zero)
  simpa only [mul_zero,sumPay] using ENNReal.Tendsto.const_mul (a:=((p ! : ℝ≥0∞)⁻¹)) hs (Or.inr hz)

lemma gap_le {A B : Inlet.Map (1+p)} (hb : Measurable (Function.uncurry B))
    (hK : Measurable (Function.uncurry D₀)) (hu : ∀ x y, D₀ x y ≤ U) (L : ℝ) :
    sumPay L p D₀ A ≤ sumPay L p D₀ B + sumPay L p (fun _ _ => U) (gap A B) := by
  unfold sumPay
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun τ _ => ?_) _
  let F (P : Vec Space 1) (Q : Vec Space (1+p)) := bind D₀ P Q * B Q (Harbor.ends P Q ∘ τ)
  have hm : Measurable (Function.uncurry F) :=
    (bind_meas hK _).mul (apply₂ hb measurable_snd (dest_meas τ))
  have hi : Measurable fun P => ∫⁻ Q, F P Q ∂Measure.pi fun _ => box L :=
    hm.lintegral_prod_right'
  unfold pay
  erw [← lintegral_add_left hi]
  refine lintegral_mono fun P => ?_
  have hx : Measurable (F P) := hm.comp measurable_prodMk_left
  erw [← lintegral_add_left hx]
  refine lintegral_mono fun Q => ?_
  let R := Harbor.ends P Q ∘ τ
  have h : A Q R ≤ B Q R + (A Q R - B Q R) := le_add_tsub
  refine le_trans (mul_le_mul_right h _) ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_left (hu _ _) _)

end Bulk.Fairway
