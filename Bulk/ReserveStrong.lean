-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ReservePass
import Bulk.ChoicePoint

/-!
# Short isolated candidates are strongly good
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Reserve

open Choice
open Bulk.Cubic (Dir)

variable {v : Space → ℝ≥0∞} {ρ ε L h c₀ C₀ R C₁ e r : ℝ} {k n j' : ℕ} [NeZero k]
  {P Q : Fin n → Fin (j' + 1) → Space} {b : Fin n → Space} {x : Fin 3 → ZMod k}

def nextCell (s : ℝ) (p : Space) (d : Dir) (c : Bool) : Fin 3 → ℤ := squareOf s p + cellStep d c

theorem cellStep_mem (d : Dir) (c : Bool) (l : Fin 3) : 0 ≤ cellStep d c l ∧ cellStep d c l ≤ 1 := by
  cases d <;> cases c <;> fin_cases l <;> simp [cellStep]

/-- The points of the next cells are close to the anchor. -/
theorem norm_sub_le_of_mem_nextCell {s : ℝ} (hs : 0 < s) {p z : Space} {d : Dir} {c : Bool}
    (hz : z ∈ planeBox s (nextCell s p d c)) : ‖z - p‖ ≤ 4 * s := by
  have h1 : ∀ l, (z l - p l) ^ 2 ≤ (2 * s) ^ 2 := fun l => by
    have h2 := hz l
    have h3 := cellStep_mem d c l
    have h4 := Int.floor_le (p l / s)
    have h5 := Int.lt_floor_add_one (p l / s)
    rw [le_div_iff₀ hs] at h4
    rw [div_lt_iff₀ hs] at h5
    simp only [nextCell, squareOf, Pi.add_apply, mem_Ico] at h2
    push_cast at h2
    have h6 : (0 : ℝ) ≤ cellStep d c l := by exact_mod_cast h3.1
    have h7 : (cellStep d c l : ℝ) ≤ 1 := by exact_mod_cast h3.2
    refine sq_le_sq' ?_ ?_ <;> nlinarith [mul_nonneg hs.le h6, mul_le_mul_of_nonneg_left h7 hs.le]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have := h1 0
  have := h1 1
  have := h1 2
  nlinarith [sq_nonneg s]

open Classical in
/-- The points of a cell that are close to a middle point of another leg have a small area. -/
theorem volume_excluded_le (hL : 0 < L) (hr0 : 0 < r) (hrs : r ≤ L / k) (Q₀ : Fin n → Space) {i : Fin n}
    {p : Space} (hp : boxOf L k p = x) {M : ℝ} (hM : 0 ≤ M)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((Finset.univ.filter fun i => boxOf L k (Q₀ i) = y).card : ℝ) ≤ M)
    (d : Dir) (c : Bool) :
    volume {z | z ∈ planeBox (L / k) (nextCell (L / k) p d c) ∧
      ∃ i', i' ≠ i ∧ torusNorm L (z - Q₀ i') ≤ r} ≤ ENNReal.ofReal (140608 * M * r ^ 3) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  have hs : 0 < L / k := by positivity
  have hsL : L / k ≤ L := div_le_self hL.le hk
  set A := Finset.univ.filter fun i' => boxOf L k (Q₀ i') ∈ boxNear 6 {x} ∧ i' = i' with hA
  have hcard : (A.card : ℝ) ≤ 2197 * M := by
    have h1 := card_near_le (L := L) Q₀ (fun i' => i' = i') 6 x hM fun y hy => by
      simpa using hcount y (Removal.boxNear_mono (by norm_num) _ hy)
    have h2 : ((2 * (6 : ℕ) + 1) ^ 3 * M : ℝ) = 2197 * M := by norm_num
    rw [h2] at h1
    convert! h1
  have hsub : {z | z ∈ planeBox (L / k) (nextCell (L / k) p d c) ∧
      ∃ i', i' ≠ i ∧ torusNorm L (z - Q₀ i') ≤ r} ⊆
      ⋃ i' ∈ A, {z | z - corner (L / k) (nextCell (L / k) p d c) ∈ cell L ∧
        torusNorm L (z - Q₀ i') ≤ r} := by
    rintro z ⟨hz, i', _, hi'⟩
    refine mem_biUnion (x := i') ?_ ⟨cell_mono hsL (mem_planeBox_iff.1 hz), hi'⟩
    have h1 := norm_sub_le_of_mem_nextCell hs hz
    have h2 : torusNorm L (Q₀ i' - p) < (6 : ℕ) * (L / k) := by
      calc torusNorm L (Q₀ i' - p) = torusNorm L ((Q₀ i' - z) + (z - p)) := by congr 1; abel
        _ ≤ torusNorm L (Q₀ i' - z) + ‖z - p‖ := torusNorm_triangle _ _ _
        _ ≤ L / k + 4 * (L / k) := by
            rw [torusNorm_sub_comm]
            exact add_le_add (hi'.trans hrs) h1
        _ < _ := by push_cast; linarith
    have h3 := mem_boxNear_of_norm hL (r := 0) (x := x) (by rw [hp]; exact self_mem_boxNear 0 x) h2
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, and_true, mem_setOf_eq]
    exact h3
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ i' ∈ A, volume {z | z - corner (L / k) (nextCell (L / k) p d c) ∈ cell L ∧
        torusNorm L (z - Q₀ i') ≤ r} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i' ∈ A, ENNReal.ofReal (64 * r ^ 3) :=
        Finset.sum_le_sum fun i' _ => volume_near_le hL hr0 _ _
    _ = ENNReal.ofReal (A.card * (64 * r ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 64 * r ^ 3)]

variable [Profile]

/-- **Strongly good legs.** -/
theorem strong_short {ρ L h r d ν C : ℝ} {k n j' : ℕ} [NeZero k]
    (hρ : 0 < ρ) (hside : 2 < L) (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j' + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16) (m : ℕ)
    {P Q : Fin n → Fin (j' + 1) → Space} {b : Fin n → Space} {x : Fin 3 → ZMod k} {i : Fin n}
    (hi : IsCandidate L r d P Q b x i) (hd : d ≤ L / k / 4)
    (hcost : (visitorCount L P Q b x : ℝ) * ((j' + 1 : ℝ) * h / ρ) ≤ 1 / 4)
    (hr : 0 < r) (hrs : r ≤ L / k) (hC : 0 ≤ C)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((Finset.univ.filter fun i => boxOf L k (Q i 0) = y).card : ℝ) ≤ C)
    (harea : 140608 * C * r ^ 3 ≤ ν * (L / k) ^ 3) :
    IsStrong (softCore ρ) L h m (L / k) r ν P Q b i := by
  have hs : 0 < L / k := one_pos.trans_le hs1
  have g1 := hi.last
  have g2 := hi.middle
  refine ⟨⟨fun k' => ?_, fun k' => ?_⟩, fun i' hi' => ⟨?_, ?_⟩, ?_, fun dd c => ?_⟩
  · linarith [hi.first k']
  · linarith [hi.second k']
  · exact hi.isolated_first i' hi'
  · exact hi.isolated_last i' hi'
  · exact passes_short hρ hside hL hh hs1 hδ m hi (by linarith) (by linarith) hi.isolated_middle hcost
  · let S := planeBox (L / k) (nextCell (L / k) (P i 0) dd c)
    let A := {z | z ∈ S ∧ ∃ i', i' ≠ i ∧ torusNorm L (z - Q i' 0) ≤ r}
    have h1 : volume A ≤ ENNReal.ofReal (140608 * C * r ^ 3) :=
      volume_excluded_le hL hr hrs (fun i => Q i 0) hi.box hC hcount dd c
    have h2 : 0 ≤ ν * (L / k) ^ 3 := le_trans (by positivity) harea
    have h3 : ENNReal.ofReal ((1 - ν) * (L / k) ^ 3) ≤ volume (S \ A) := by
      rw [sub_mul, one_mul, ENNReal.ofReal_sub _ h2, ← volume_planeBox hs (nextCell (L / k) (P i 0) dd c)]
      exact le_trans (tsub_le_tsub_left (h1.trans (ENNReal.ofReal_le_ofReal harea)) _) le_measure_sdiff
    refine h3.trans (measure_mono ?_)
    rintro z ⟨hz, hz1⟩
    have h6 := norm_sub_le_of_mem_nextCell hs hz
    exact ⟨hz, passes_short hρ hside hL hh hs1 hδ m hi (by linarith) (by
      calc ‖b i - z‖ = ‖((b i - Q i 0) + (Q i 0 - P i 0)) - (z - P i 0)‖ := by congr 1; abel
        _ ≤ (‖b i - Q i 0‖ + ‖Q i 0 - P i 0‖) + ‖z - P i 0‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by linarith)
      (fun i' hi' => lt_of_not_ge fun he => hz1 ⟨hz, i', hi', he⟩) hcost⟩

end Bulk.Reserve
