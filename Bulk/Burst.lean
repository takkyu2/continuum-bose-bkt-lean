module

public import Bulk.VisitBoundBoxes
public import Bulk.FreePathsLong

/-!
# A mesh-independent covering estimate in three dimensions

For a path of duration δ and spatial scale s split each half into at
most 1 + D²δ/s² pieces. The union bound over pieces costs only a
polynomial in D, and every bad piece has a Gaussian tail in D.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Bulk.VisitBound

open FreePaths
open Sausage (walkPos shiftSteps)

def badWalk (s : ℝ) (r m : ℕ) : Set (ℕ → Space) :=
  {ω | (fun i : Fin (r+1) => walkPos ω i.val) ∈ excursion s r m}

theorem measurableSet_badWalk (s : ℝ) (r m : ℕ) : MeasurableSet (badWalk s r m) :=
  (measurableSet_excursion s r m).preimage
    (measurable_pi_iff.mpr fun i => measurable_walkPos i.val)

theorem first_badWalk (s : ℝ) (r m : ℕ) : DependsOnFirst (r/2) (badWalk s r m) := by
  intro ω ω' h
  have he (i : Fin (r+1)) (hi : i.val ≤ r/2) : walkPos ω i.val = walkPos ω' i.val :=
    walkPos_congr (fun k hk => h k (hk.trans_le hi))
  constructor
  · rintro ⟨i,hi,hs⟩
    refine ⟨i,hi,?_⟩
    dsimp only
    rw [← he i hi, ← he _ ((origin_le _ _).trans hi)]
    exact hs
  · rintro ⟨i,hi,hs⟩
    refine ⟨i,hi,?_⟩
    dsimp only
    rw [he i hi,he _ ((origin_le _ _).trans hi)]
    exact hs

theorem excursion_indicator_le {j : ℕ} (s : ℝ) (m : ℕ) (a z : Space) (ω : ℕ → Space) :
    (excursion s (j+1) m).indicator (1 : (Fin (j+2) → Space) → ℝ≥0∞)
      (withEnd (fun k : Fin (j+1) => a + walkPos ω k) z) ≤ (badWalk s (j+1) m).indicator 1 ω := by
  refine indicator_one_le fun hl => ?_
  obtain ⟨i, hi, hs⟩ := hl
  have ho := origin_le m i
  rw [withEnd_of_lt _ _ (by omega), withEnd_of_lt _ _ (by omega), add_sub_add_left_eq_sub] at hs
  rw [indicator_of_mem (show ω ∈ badWalk s (j+1) m from ⟨i, hi, hs⟩), Pi.one_apply]

theorem badWalk_le {h s : ℝ} [hh : Fact (0 < h)] {r m : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) :
    freeWalk h (badWalk s r m) ≤
      ENNReal.ofReal (m * (8 * Real.exp (-(s^2 / (8 * (r * h / m)))))) := by
  have hp := hh.out
  let q := r / 2 / m
  let A := {ω : ℕ → Space | s ≤ maxDisp q ω}
  have ha : MeasurableSet A := measurableSet_le measurable_const (measurable_maxDisp q)
  have hsub : badWalk s r m ⊆ ⋃ t ∈ Finset.range m, shiftSteps (t * stride r m) ⁻¹' A := by
    rintro ω ⟨i,hi,hd⟩
    refine mem_biUnion (Finset.mem_range.mpr (slot_lt hm i hi)) ?_
    change s ≤ maxDisp q (shiftSteps (origin m i).val ω)
    refine le_maxDisp_iff.mpr ⟨_,within_slot m i,?_⟩
    have he := Sausage.walkPos_add ω (origin m i).val (i.val - (origin m i).val)
    rw [Nat.add_sub_of_le (origin_le m i)] at he
    change s ≤ ‖walkPos ω i.val - walkPos ω (origin m i).val‖ at hd
    rw [he, add_sub_cancel_left] at hd
    exact hd
  have ht : (q:ℝ) * h ≤ r * h / m := by
    rw [le_div_iff₀ (by positivity), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (Nat.div_mul_le_self (r/2) m).trans (Nat.div_le_self r 2)) hp.le
  calc _ ≤ ∑ t ∈ Finset.range m, freeWalk h (shiftSteps (t * stride r m) ⁻¹' A) :=
           (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ Finset.range m,
        ENNReal.ofReal (8 * Real.exp (-(s^2 / (8 * (r * h / m))))) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [freeWalk_preimage_shift _ ha]
          exact freeWalk_le_maxDisp (by positivity) ht hs.le
    _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]


/-- The polynomial cost of the union bound is absorbed uniformly in the mesh. -/
theorem chunk_cost {s δ D : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ 2 * s^2) :
    (chunks s δ D : ℝ) * (8 * Real.exp (-(s^2 / (8 * (δ / (chunks s δ D : ℝ)))))) ≤
    (16 * Real.exp (-(D^2/144))) ^ 2 := by
  let m := chunks s δ D
  have hm : (0:ℝ) < m := by exact_mod_cast chunks_pos s δ D
  have hlow : D^2 * (δ / s^2) ≤ m := by
    unfold m chunks
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hhigh : (m:ℝ) ≤ 2 * D^2 + 1 := by
    unfold m chunks
    push_cast
    refine add_le_add_left ((Nat.floor_le (by positivity)).trans ?_) _
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hδs) (sq_nonneg _)
  have h1 : D^2 / 8 ≤ s^2 / (8 * (δ / (m:ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hlow
    field_simp
    linarith
  have h2 : (m:ℝ) * 8 ≤ 256 * Real.exp (D^2/16) := by
    linarith [Real.add_one_le_exp (D^2/16)]
  rw [← mul_assoc]
  calc _ ≤ 256 * Real.exp (D^2/16) * Real.exp (-(D^2/8)) :=
            mul_le_mul h2 (Real.exp_le_exp.mpr (neg_le_neg h1)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul, show (16:ℝ)^2 = 256 by norm_num]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg D]))
        (by norm_num)

theorem combined_cost {D H : ℝ} (hH : 0 ≤ H) :
    ENNReal.ofReal (Real.exp (-(144⁻¹ * D^2 - 4)) * H) +
      (ENNReal.ofReal (8 * (16 * Real.exp (-(D^2/144))) * H) +
       ENNReal.ofReal (8 * (16 * Real.exp (-(D^2/144))) * H)) ≤
    ENNReal.ofReal (Real.exp (-(144⁻¹ * D^2 - 8)) * H) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h4 : 52 ≤ Real.exp 4 := by
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    exact (show (52:ℝ) ≤ (2.7:ℝ)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have he : Real.exp 4 + 256 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = 4+4 by norm_num, Real.exp_add]
    nlinarith
  rw [show -(144⁻¹ * D^2 - 4) = 4 + -(D^2/144) by ring,
    show -(144⁻¹ * D^2 - 8) = 8 + -(D^2/144) by ring, Real.exp_add, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ Real.exp (-(D^2/144)) * H by positivity)]

theorem excessive_rare {L s h D : ℝ} {r : ℕ} (hh : 0 < h) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (hs : 0 < s) (hδs : r * h ≤ 2 * s^2) :
    IsRareTest L h (144⁻¹ * D^2 - 8) (excessive s (r*h) D r) := by
  haveI : Fact (0 < h) := ⟨hh⟩
  obtain ⟨j, rfl⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
  push_cast at hδs ⊢
  set δ := ((j:ℝ)+1) * h
  have hδ : 0 < δ := by positivity
  let m := chunks s δ D
  let Lg := {l : Fin (j+2) → Space | IsLong (D * √δ) l}
  let B := excursion s (j+1) m
  let rev : (Fin (j+2) → Space) → Fin (j+2) → Space := fun w i => w i.rev
  have hrm : Measurable rev := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hm : MeasurableSet B := measurableSet_excursion _ _ _
  have hL : MeasurableSet Lg := measurableSet_isLong _ _
  have hme : MeasurableSet (excessive s δ D (j+1)) := hL.union (hm.union (hm.preimage hrm))
  refine isRareTest_of_armIntegral hme (fun w u => ?_) fun a z => ?_
  · simp [excessive,excursion,IsLong]
  let θ := 16 * Real.exp (-(D^2/144))
  have hθ : 0 ≤ θ := by positivity
  have hp : freeWalk h (badWalk s (j+1) m) ≤ ENNReal.ofReal (θ^2) := by
    refine (badWalk_le (by omega) hs (chunks_pos _ _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact chunk_cost hs hδ hδs
  have hi : Measurable (B.indicator (1 : (Fin (j+2) → Space) → ℝ≥0∞)) :=
    measurable_one.indicator hm
  have hiL : Measurable (Lg.indicator (1 : (Fin (j+2) → Space) → ℝ≥0∞)) :=
    measurable_one.indicator hL
  have h1 := armIntegral_le_of_first (h := h) (j := j) (p := (j+1)/2)
    (by omega) hθ (measurableSet_badWalk _ _ _) (first_badWalk _ _ _) hp a z
    (f := fun w => B.indicator 1 (withEnd w z)) (by fun_prop)
    (excursion_indicator_le s m a z)
  have h2 := armIntegral_le_of_last (h := h) (j := j) (p := (j+1)/2)
    (by omega) hθ (measurableSet_badWalk _ _ _) (first_badWalk _ _ _) hp a z
    (F := fun l => B.indicator 1 (rev l)) (hi.comp hrm) fun ω => by
      simp only [rev, Fin.rev_rev]
      exact excursion_indicator_le s m z a ω
  have h3 := armIntegral_isLong_le (h := h) (j := j) hD a z
  refine (armIntegral_le_add a z
    (f := fun w => Lg.indicator 1 (withEnd w z))
    (g := fun w => B.indicator 1 (withEnd w z) + B.indicator 1 (rev (withEnd w z)))
    (by fun_prop) (fun w => ?_)).trans ?_
  · refine indicator_one_le fun hw => ?_
    rcases hw with h | h | h
    · rw [indicator_of_mem (show withEnd w z ∈ Lg from h)]
      exact le_self_add
    · rw [indicator_of_mem (show withEnd w z ∈ B from h)]
      exact le_self_add.trans le_add_self
    · rw [indicator_of_mem (show rev (withEnd w z) ∈ B from h)]
      exact le_add_self.trans le_add_self
  · have h12 := armIntegral_le_add (h := h) (j := j) a z
      (u := fun w => B.indicator 1 (withEnd w z) + B.indicator 1 (rev (withEnd w z)))
      (f := fun w => B.indicator 1 (withEnd w z))
      (g := fun w => B.indicator 1 (rev (withEnd w z))) (by fun_prop) (fun _ => le_rfl)
    exact (add_le_add h3 (h12.trans (add_le_add h1 h2))).trans
      (combined_cost (Unfold.heat_nonneg (by positivity) _))

theorem exists_rare_excessive : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (L h D s : ℝ) (r : ℕ),
    0 < h → 0 ≤ D → 1 ≤ r → 0 < s → r * h ≤ 2 * s^2 →
      IsRareTest L h (κ * D^2 - C) (excessive s (r*h) D r) :=
  ⟨144⁻¹,8,by norm_num,by norm_num,fun _ _ _ _ _ => excessive_rare⟩

end Bulk.VisitBound
