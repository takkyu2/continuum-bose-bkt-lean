-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ReserveCount
public import Bulk.Soft

/-!
# Short arms in a bounded potential
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Reserve

variable [Profile]

open Choice

/-- The obstacles that visit the neighbourhood of the box `x`. -/
def visitors (L : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P : Fin n → Fin (j' + 1) → Space) (f : Fin n → Space)
    (x : Fin 3 → ZMod k) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => Visits L 150 x (withEnd (P i) (f i))

theorem arm_passes {ρ L h : ℝ} {k n j' : ℕ} [NeZero k]
    (hρ : 0 < ρ) (hside : 2 < L) (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j' + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16)
    (m : ℕ) (c : Fin n → Fin (j' + 1) → Space) (f : Fin n → Space) (x : Fin 3 → ZMod k)
    (i : Fin n) (a z : Space)
    (ha : ∃ p : Space, boxOf L k p = x ∧ ‖a - p‖ ≤ 6 * (L / k)) (haz : ‖z - a‖ ≤ 6 * (L / k))
    (hcost : ((visitors L c f x).card : ℝ) * ((j' + 1 : ℝ) * h / ρ) ≤ 1 / 4) :
    ENNReal.ofReal (heat ((j' + 1) * h) (z - a) / 2) ≤
      armKernel (softCore ρ) L h m (L / k) (Finset.univ.erase i) c a z := by
  have hs : 0 < L / k := one_pos.trans_le hs1
  refine Soft.arm_lower hρ hside hs hh hδ m _ (visitors L c f x) c a z haz ?_ hcost
  · intro i' _ hi'V w hwa hw hcontact
    refine hi'V ?_
    obtain ⟨p, hp, hap⟩ := ha
    obtain ⟨k', hk'⟩ := hcontact
    simp only [visitors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨k'.castSucc, ?_⟩
    rw [withEnd_castSucc]
    have h1 : torusNorm L (c i' k' - p) < (18 : ℕ) * (L / k) := by
      calc torusNorm L (c i' k' - p) = torusNorm L ((c i' k' - w k') + ((w k' - w 0) + (a - p))) := by
            rw [hwa]; congr 1; abel
        _ ≤ torusNorm L (c i' k' - w k') + ‖(w k' - w 0) + (a - p)‖ := torusNorm_triangle _ _ _
        _ ≤ L / k + (10 * (L / k) + 6 * (L / k)) := by
            rw [torusNorm_sub_comm]
            refine add_le_add (hk'.trans hs1) ((norm_add_le _ _).trans (add_le_add (hw k') hap))
        _ < _ := by push_cast; linarith
    have h2 := mem_boxNear_of_norm hL (r := 0) (x := x) (by rw [hp]; exact self_mem_boxNear 0 x) h1
    exact Removal.boxNear_mono (by norm_num) _ h2

/-- The number of all visiting arms. -/
def visitorCount (L : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Space)
    (b : Fin n → Space) (x : Fin 3 → ZMod k) : ℕ :=
  (visitors L P (fun i => Q i 0) x).card + (visitors L Q b x).card


theorem passes_short {ρ L h r d : ℝ} {k n j' : ℕ} [NeZero k]
    (hρ : 0 < ρ) (hside : 2 < L) (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j' + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16) (m : ℕ)
    {P Q : Fin n → Fin (j' + 1) → Space} {b : Fin n → Space} {x : Fin 3 → ZMod k} {i : Fin n}
    (hi : IsCandidate L r d P Q b x i) {z : Space}
    (ha : ‖z - P i 0‖ ≤ 6 * (L / k)) (hb : ‖b i - z‖ ≤ 6 * (L / k))
    (hsep : ∀ i', i' ≠ i → r < torusNorm L (z - Q i' 0))
    (hcost : (visitorCount L P Q b x : ℝ) * ((j' + 1 : ℝ) * h / ρ) ≤ 1 / 4) :
    PassesTests (softCore ρ) L h m (L / k) r P Q b (Finset.univ.erase i) i z := by
  refine ⟨ha, hb, fun i' hi' => hsep i' (Finset.ne_of_mem_erase hi'), ?_, ?_⟩
  · refine arm_passes hρ hside hL hh hs1 hδ m P (fun i => Q i 0) x i _ _
      ⟨P i 0, hi.box, by rw [sub_self, norm_zero]; linarith⟩ ha (le_trans ?_ hcost)
    gcongr
    exact Nat.le_add_right _ _
  · refine arm_passes hρ hside hL hh hs1 hδ m Q b x i _ _ ⟨P i 0, hi.box, ha⟩ hb (le_trans ?_ hcost)
    gcongr
    exact Nat.le_add_left _ _

end Bulk.Reserve
