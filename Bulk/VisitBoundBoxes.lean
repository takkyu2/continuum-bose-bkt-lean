-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmDefs
import Bulk.FieldBoundBoxes

/-!
# Boxes visited by a path

We cover the two halves by blocks in time. Outside the event of a
displacement of one side within some block, the visits are controlled by
the number of blocks, without raising the diameter to the third power.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.VisitBound

variable {k : ℕ} [NeZero k]

theorem mem_boxNear {r : ℕ} {B : Finset (Fin 3 → ZMod k)} {c : Fin 3 → ZMod k} :
    c ∈ boxNear r B ↔ ∃ c' ∈ B, ∀ i, (c i - c' i).valMinAbs.natAbs ≤ r := by
  simp [boxNear]

theorem boxNear_mono {r r' : ℕ} (h : r ≤ r') (B : Finset (Fin 3 → ZMod k)) :
    boxNear r B ⊆ boxNear r' B := by
  intro c hc
  obtain ⟨c', hc', h1⟩ := mem_boxNear.1 hc
  exact mem_boxNear.2 ⟨c', hc', fun i => (h1 i).trans h⟩

theorem mem_boxNear_trans {a b : ℕ} {B : Finset (Fin 3 → ZMod k)} {c c' : Fin 3 → ZMod k}
    (h : c ∈ boxNear a {c'}) (h' : c' ∈ boxNear b B) : c ∈ boxNear (b + a) B := by
  obtain ⟨c₁, hc₁, h1⟩ := mem_boxNear.1 h
  obtain ⟨c₂, hc₂, h2⟩ := mem_boxNear.1 h'
  rw [Finset.mem_singleton] at hc₁
  subst hc₁
  refine mem_boxNear.2 ⟨c₂, hc₂, fun i => ?_⟩
  have h3 : c i - c₂ i = (c i - c₁ i) + (c₁ i - c₂ i) := by ring
  rw [h3]
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
  have := h1 i
  have := h2 i
  omega

theorem mem_boxNear_symm {a : ℕ} {c c' : Fin 3 → ZMod k} (h : c ∈ boxNear a {c'}) :
    c' ∈ boxNear a {c} := by
  obtain ⟨c₁, hc₁, h1⟩ := mem_boxNear.1 h
  rw [Finset.mem_singleton] at hc₁
  subst hc₁
  refine mem_boxNear.2 ⟨c, Finset.mem_singleton_self _, fun i => ?_⟩
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  exact h1 i

theorem mem_boxNear_self {B : Finset (Fin 3 → ZMod k)} (hB : B.Nonempty) (c : Fin 3 → ZMod k) :
    c ∈ boxNear k B := by
  obtain ⟨c', hc'⟩ := hB
  exact mem_boxNear.2 ⟨c', hc', fun i => (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)⟩

/-- Points at a distance of at most `R` sides lie in boxes that are `R`-neighbours. -/
theorem boxOf_mem_of_norm_le {L : ℝ} (hL : 0 < L) {R : ℕ} {x y : Space}
    (h : ‖x - y‖ ≤ R * (L / k)) : boxOf L k x ∈ boxNear R {boxOf L k y} := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  refine mem_boxNear.2 ⟨_, Finset.mem_singleton_self _, fun i => ?_⟩
  have h1 : |x i * k / L - y i * k / L| ≤ R := by
    have h2 : x i * k / L - y i * k / L = (x - y) i * (k / L) := by
      rw [PiLp.sub_apply]; ring
    rw [h2, abs_mul, abs_of_pos (div_pos hk hL)]
    have h3 := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs] at h3
    calc _ ≤ R * (L / k) * (k / L) := by gcongr; exact h3.trans h
      _ = R := by field_simp
  set s := x i * k / L
  set t := y i * k / L
  have h2 : boxOf L k x i - boxOf L k y i = ((⌊s⌋ - ⌊t⌋ : ℤ) : ZMod k) := by
    simp only [boxOf]
    push_cast
    simp [s, t]
  rw [h2]
  refine (FieldBound.natAbs_valMinAbs_intCast_le k _).trans ?_
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  have h5 := Int.floor_le t
  have h6 := Int.lt_floor_add_one t
  obtain ⟨h7, h8⟩ := abs_le.1 h1
  have h9 : ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) < ((R + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h10 : ((-(R + 1) : ℤ) : ℝ) < ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith
  have h11 : ⌊s⌋ - ⌊t⌋ < (R + 1 : ℤ) := by exact_mod_cast h9
  have h12 : -(R + 1 : ℤ) < ⌊s⌋ - ⌊t⌋ := by exact_mod_cast h10
  omega

theorem boxOf_mem_ceil {L : ℝ} (hL : 0 < L) {d : ℝ} {x y : Space} (h : ‖x - y‖ ≤ d) :
    boxOf L k x ∈ boxNear ⌈d / (L / k)⌉₊ {boxOf L k y} := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  refine boxOf_mem_of_norm_le hL (h.trans ?_)
  calc d = d / (L / k) * (L / k) := by field_simp
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

/-- A point near a path that visits the neighbourhood of a box of `U`. -/
theorem boxOf_mem_of_visits {L : ℝ} (hL : 0 < L) {A : ℕ} {U : Finset (Fin 3 → ZMod k)}
    {c : Fin 3 → ZMod k} (hc : c ∈ U) {r : ℕ} {w : Fin (r + 1) → Space} (hw : Visits L A c w)
    {d e : ℝ} (hd : ∀ i i', ‖w i - w i'‖ ≤ d) {x : Space} {i : Fin (r + 1)} (hx : ‖x - w i‖ ≤ e) :
    boxOf L k x ∈ boxNear (A + ⌈(e + d) / (L / k)⌉₊) U := by
  obtain ⟨i', hi'⟩ := hw
  have h1 : boxOf L k (w i') ∈ boxNear A U := by
    obtain ⟨c', hc', h2⟩ := mem_boxNear.1 hi'
    rw [Finset.mem_singleton] at hc'
    exact mem_boxNear.2 ⟨c', hc' ▸ hc, h2⟩
  refine mem_boxNear_trans (boxOf_mem_ceil hL ?_) h1
  calc ‖x - w i'‖ = ‖(x - w i) + (w i - w i')‖ := by congr 1; abel
    _ ≤ ‖x - w i‖ + ‖w i - w i'‖ := norm_add_le _ _
    _ ≤ e + d := add_le_add hx (hd i i')

/-! ### Time blocks -/

@[expose] noncomputable def chunks (s δ D : ℝ) : ℕ := ⌊D ^ 2 * (δ / s ^ 2)⌋₊ + 1

theorem chunks_pos (s δ D : ℝ) : 0 < chunks s δ D := Nat.succ_pos _

@[expose] def stride (r m : ℕ) : ℕ := r / 2 / m + 1

theorem stride_pos (r m : ℕ) : 0 < stride r m := Nat.succ_pos _

@[expose] def origin {r : ℕ} (m : ℕ) (i : Fin (r+1)) : Fin (r+1) :=
  ⟨i.val / stride r m * stride r m, lt_of_le_of_lt (Nat.div_mul_le_self _ _) i.isLt⟩

theorem origin_le {r : ℕ} (m : ℕ) (i : Fin (r+1)) : (origin m i).val ≤ i.val :=
  Nat.div_mul_le_self _ _

theorem slot_lt {r m : ℕ} (hm : 0 < m) (i : Fin (r+1)) (hi : i.val ≤ r / 2) :
    i.val / stride r m < m := by
  rw [Nat.div_lt_iff_lt_mul (stride_pos _ _), mul_comm]
  exact lt_of_le_of_lt hi ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))

theorem within_slot {r : ℕ} (m : ℕ) (i : Fin (r+1)) :
    i.val - (origin m i).val ≤ r / 2 / m := by
  have h := Nat.mod_lt i.val (stride_pos r m)
  rw [Nat.mod_eq_sub_div_mul] at h
  exact Nat.le_of_lt_succ h

/-- Failure to stay within one side of a block start in the first half. -/
@[expose] def excursion (s : ℝ) (r m : ℕ) : Set (Fin (r+1) → Space) :=
  {w | ∃ i : Fin (r+1), i.val ≤ r/2 ∧ s ≤ ‖w i - w (origin m i)‖}

theorem measurableSet_excursion (s : ℝ) (r m : ℕ) : MeasurableSet (excursion s r m) := by
  unfold excursion
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  rw [ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (by fun_prop))

@[expose] def excessive (s δ D : ℝ) (r : ℕ) : Set (Fin (r+1) → Space) :=
  {w | IsLong (D * √δ) w ∨ w ∈ excursion s r (chunks s δ D) ∨
    (fun i => w i.rev) ∈ excursion s r (chunks s δ D)}

open Classical in
/-- On each half one ball of radius s suffices per block. -/
theorem card_visits_le {L : ℝ} (hL : 0 < L) (A : ℕ) (U : Finset (Fin 3 → ZMod k)) {r : ℕ}
    {w : Fin (r + 1) → Space} {δ D : ℝ} (hδ : 0 < δ)
    (hw : w ∉ excessive (L/k) δ D r) :
    ((U.filter fun c => Visits L A c w).card : ℝ) ≤
      2 * (2 * A + 3) ^ 3 * (1 + D ^ 2 * (δ / (L / k) ^ 2)) := by
  let m := chunks (L/k) δ D
  have hm : 0 < m := chunks_pos _ _ _
  let idx : ℕ → Fin (r+1) := fun t => ⟨min (t * stride r m) r, by omega⟩
  let B : (Fin (r+1) → Space) → Finset (Fin 3 → ZMod k) :=
    fun f => (Finset.range m).image fun t => boxOf L k (f (idx t))
  have small (f : Fin (r+1) → Space) : (B f).card ≤ m :=
    Finset.card_image_le.trans_eq (Finset.card_range m)
  have cover (f : Fin (r+1) → Space) (hf : f ∉ excursion (L/k) r m)
      (i : Fin (r+1)) (hi : i.val ≤ r/2) : boxOf L k (f i) ∈ boxNear 1 (B f) := by
    have hdist : ‖f i - f (origin m i)‖ < L/k :=
      lt_of_not_ge fun h => hf ⟨i,hi,h⟩
    have h := boxOf_mem_of_norm_le (k := k) hL (R := 1)
      (x := f i) (y := f (origin m i)) (by simpa using hdist.le)
    obtain ⟨c,hc,hc'⟩ := mem_boxNear.mp h
    rw [Finset.mem_singleton] at hc
    refine mem_boxNear.mpr ⟨c,Finset.mem_image.mpr
      ⟨_, Finset.mem_range.mpr (slot_lt hm i hi), ?_⟩, hc'⟩
    have he : idx (i.val / stride r m) = origin m i :=
      Fin.ext (min_eq_left ((origin_le m i).trans (Nat.le_of_lt_succ i.isLt)))
    rw [he,hc]
  let rev := fun i : Fin (r+1) => w i.rev
  have h1 : (U.filter fun c => Visits L A c w) ⊆ boxNear (1 + A) (B w ∪ B rev) := by
    intro c hc
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hc).2
    refine mem_boxNear_trans (mem_boxNear_symm hi) ?_
    by_cases h : i.val ≤ r/2
    · obtain ⟨b,hb,hd⟩ := mem_boxNear.mp
        (cover w (fun h' => hw (.inr (.inl h'))) i h)
      exact mem_boxNear.mpr ⟨b,Finset.mem_union_left _ hb,hd⟩
    · have hi' : i.rev.val ≤ r/2 := by rw [Fin.val_rev]; omega
      have hh := cover rev (fun h' => hw (.inr (.inr h'))) i.rev hi'
      simp only [rev,Fin.rev_rev] at hh
      obtain ⟨b,hb,hd⟩ := mem_boxNear.mp hh
      exact mem_boxNear.mpr ⟨b,Finset.mem_union_right _ hb,hd⟩
  have h2 := (Finset.card_le_card h1).trans (FieldBound.card_boxNear_le _ _)
  have h3 := h2.trans (Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (small w) (small rev))))
  have h4 : ((U.filter fun c => Visits L A c w).card : ℝ) ≤
      ((m:ℝ) + m) * (2 * (1 + A) + 1) ^ 3 := by exact_mod_cast h3
  have h5 : (m:ℝ) ≤ 1 + D ^ 2 * (δ / (L / k) ^ 2) := by
    unfold m chunks
    push_cast
    rw [add_comm]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  refine h4.trans ?_
  calc _ = 2 * (2 * (A:ℝ) + 3) ^ 3 * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The first of the neighbourhoods of `U` that contains two given points. -/
theorem exists_colour (L : ℝ) {U : Finset (Fin 3 → ZMod k)} (hU : U.Nonempty) (x x' : Space) :
    ∃ M : ℕ, M ≤ k ∧ boxOf L k x ∈ boxNear M U ∧ boxOf L k x' ∈ boxNear M U ∧
      ∀ n, boxOf L k x ∈ boxNear n U → boxOf L k x' ∈ boxNear n U → M ≤ n := by
  classical
  have h : ∃ n, boxOf L k x ∈ boxNear n U ∧ boxOf L k x' ∈ boxNear n U :=
    ⟨k, mem_boxNear_self hU _, mem_boxNear_self hU _⟩
  exact ⟨Nat.find h, Nat.find_min' h ⟨mem_boxNear_self hU _, mem_boxNear_self hU _⟩,
    (Nat.find_spec h).1, (Nat.find_spec h).2, fun n h1 h2 => Nat.find_min' h ⟨h1, h2⟩⟩

theorem measurableSet_visits (L : ℝ) (A : ℕ) (c : Fin 3 → ZMod k) (r : ℕ) :
    MeasurableSet {w : Fin (r + 1) → Space | Visits L A c w} := by
  have h : {w : Fin (r + 1) → Space | Visits L A c w} =
      ⋃ i, (fun w => w i) ⁻¹' {x | boxOf L k x ∈ (boxNear A {c} : Set (Fin 3 → ZMod k))} := by
    ext w; simp [Visits]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i (FieldBound.measurableSet_boxOf L k _)

theorem visits_add_period {L : ℝ} (hL : 0 < L) (A : ℕ) (c : Fin 3 → ZMod k) {r : ℕ}
    (w : Fin (r + 1) → Space) (u : Fin 3 → ℤ) :
    Visits L A c (fun i => w i + period L u) ↔ Visits L A c w := by
  simp only [Visits, FieldBound.boxOf_add_period hL]

end Bulk.VisitBound
