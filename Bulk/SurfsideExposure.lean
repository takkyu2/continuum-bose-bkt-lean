module

public import Bulk.SurfsideProbe

/-! # Summing one-leg interaction costs before choosing the environment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

lemma energy (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ) (P Q : Leg j) :
    ENNReal.ofReal (legEnergy v L h l P Q) =
      ∑ w, ENNReal.ofReal h * potential v L l (P w) (Q w) := by
  rw [legEnergy,ENNReal.ofReal_mul hh.le,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => ENNReal.toReal_nonneg),mul_sum]
  rfl

lemma bridge_sum {α : Type} (S : Finset α) {f : α → Leg j → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (L h : ℝ) (x y : Space) :
    bridge L h x y (fun P => ∑ i ∈ S, f i P) =
      ∑ i ∈ S, bridge L h x y (f i) := by
  simp only [bridge,mul_sum]
  exact lintegral_finsetSum _ fun i _ => (arc_meas L h y _).mul (hf i)

lemma bridge_mul (hU : U ≠ ∞) (F : Leg j → ℝ≥0∞) (L h : ℝ) (x y : Space) :
    bridge L h x y (fun P => U * F P) = U * bridge L h x y F := by
  rw [bridge,bridge,← lintegral_const_mul' _ _ hU]
  exact lintegral_congr fun _ => mul_left_comm ..

lemma probe_meas (hv : Measurable v) (L : ℝ) (l : ℕ) (w : Fin (j+1)) (z : Space) :
    Measurable fun P : Leg j => potential v L l (P w) z :=
  Anchor.apply₂ (potential_meas hv L l) (measurable_pi_apply _) measurable_const

lemma bridge_energy (hv : Measurable v) (hh : 0 < h) (L : ℝ) (l : ℕ)
    (x y : Space) (Q : Leg j) :
    bridge L h x y (fun P => ENNReal.ofReal (legEnergy v L h l P Q)) =
      ∑ w, ENNReal.ofReal h * bridge L h x y (fun P => potential v L l (P w) (Q w)) := by
  simp_rw [energy v L hh l _ Q]
  rw [bridge_sum _ (f:=fun w P => ENNReal.ofReal h * potential v L l (P w) (Q w))
    (fun w => measurable_const.mul (probe_meas hv _ _ _ _))]
  exact sum_congr rfl fun _ _ => bridge_mul ENNReal.ofReal_ne_top _ _ _ _ _

omit [DecidableEq ι] [Fintype ι] in
lemma visits (hv : Measurable v) (hg : Guard v C R) (hh : 0 < h) (hf : h ≤ 1/2)
    (hL : 2*√(duration h j) < L) (hb : 0 < b) (hl : b ≤ L) (ht : duration h j * d ≤ 1)
    (hδ : 0 < δ) (he : δ ≤ d*b^3) (h₀ : Spaced L b S P₀) (h₁ : Spaced L b S P₁)
    (l : ℕ) (Q : Leg j) :
    (∑ i ∈ S, bridge L h (P₀ i) (P₁ i) (fun P => ENNReal.ofReal (legEnergy v L h l P Q))) ≤
      ENNReal.ofReal ((C*crest (duration h j/2)) * Porch.total δ) := by
  have hc := crest_pos (half_pos (duration_pos hh j))
  have hC := hg.pos
  simp_rw [bridge_energy hv hh]
  rw [sum_comm,ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal (sum_limit hh hf hb ht hδ he)) _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hh.le (Porch.limit_nn _ _ hb)),mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum,ENNReal.ofReal_mul hh.le,mul_left_comm _ (ENNReal.ofReal h)]
  exact mul_le_mul_right (many hg hh hb hL hl h₀ h₁ _ _ _) _

lemma free_exposure (hv : Measurable v) (hh : 0 < h) (L : ℝ) (l : ℕ)
    (x y : Space) (i : Fin n) (Y : Paths n j) :
    bridge L h x y (fun P => ENNReal.ofReal (exposure v L h l i Y P)) ≤
      ∑ a, bridge L h x y (fun P => ENNReal.ofReal (legEnergy v L h l P (Y a))) := by
  have he (P : Leg j) := ENNReal.ofReal_sum_of_nonneg (s:=univ.erase i)
    (f:=fun a => legEnergy v L h l P (Y a)) (fun _ _ => legEnergy_nonneg v L hh.le l _ _)
  simp_rw [exposure,he]
  have hm (a : Fin n) : Measurable fun P => ENNReal.ofReal (legEnergy v L h l P (Y a)) :=
    (Anchor.apply₂ (measurable_legEnergy hv L h l j) measurable_id measurable_const).ennreal_ofReal
  rw [bridge_sum _ hm]
  exact sum_le_sum_of_subset (erase_subset _ _)

def levy (C δ : ℝ) := 8 * C * Porch.total δ

lemma levy_pos (hC : 0 < C) (hδ : 0 < δ) : 0 < levy C δ := by
  have := Porch.total_pos hδ;unfold levy;positivity

lemma exposure_sum (hv : Measurable v) (hg : Guard v C R) (hh : 0 < h) (hf : h ≤ 1/2)
    (hL : 2*√(duration h j) < L) (hb : 0 < b) (hl : b ≤ L) (ht : duration h j * d ≤ 1)
    (hδ : 0 < δ) (he : δ ≤ d*b^3) {S : Finset (Fin n)}
    (h₀ : Spaced L b S (fun i => Y i 0)) (h₁ : Spaced L b S (fun i => Y (π i) 0)) (l : ℕ) :
    (∑ i ∈ S, bridge L h (Y i 0) (Y (π i) 0)
      (fun P => ENNReal.ofReal (exposure v L h l i Y P))) ≤
      ENNReal.ofReal ((n:ℝ) * (levy C δ * crest (duration h j))) := by
  refine (sum_le_sum fun i _ => free_exposure hv hh L l _ _ _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun a _ => visits hv hg hh hf hL hb hl ht hδ he h₀ h₁ l (Y a)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  have hc := hg.pos
  have hm := Porch.total_pos hδ
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Cabin.half_crest (duration_pos hh j)) hc.le) hm.le) ?_
  unfold levy;exact le_of_eq (by ring)

end Bulk.Surfside
