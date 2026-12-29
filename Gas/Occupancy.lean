module

public import BoseGas2D.Gas.FieldBoundBoxes

/-!
# Occupation energy in a bounded region

Subdivide each coarse box into squares of side at most 1/2. Occupancy
t in such a square contributes t(t−1) ordered pairs within unit distance.
A linear lower bound of any fixed slope, with a controlled intercept,
is enough for the local heat trace.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas.Disk

theorem pay_fibers {α : Type*} [DecidableEq α] {n : ℕ} (B : Finset α) (b : Fin n → α)
    (hb : ∀ i, b i ∈ B) {P : Fin n → Fin n → ℝ} (hp : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, i ≠ j → b i = b j → 1 ≤ P i j) {r : ℝ} (hr : 1 ≤ r) :
    r * (n - B.card * r) ≤ ∑ i, ∑ j, P i j := by
  let F := fun a => Finset.univ.filter (fun i => b i = a)
  have hn : ∑ a ∈ B, ((F a).card : ℝ) = n := by
    simpa [F] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := B) (g := b) (fun i _ => hb i) (fun _ => (1 : ℝ))
  rw [← Finset.sum_fiberwise_of_maps_to (t := B) (g := b) (fun i _ => hb i)]
  have he : r * (n - B.card * r) = ∑ a ∈ B, r * ((F a).card - r) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hn, Finset.sum_const, nsmul_eq_mul]
  rw [he]
  refine Finset.sum_le_sum fun a _ => ?_
  have aux (i : Fin n) (hi : i ∈ F a) : ((F a).card : ℝ) - 1 ≤ ∑ j, P i j := by
    calc
      _ = ∑ j ∈ F a, ((1 : ℝ) - if i = j then 1 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_ite_eq, if_pos hi]
      _ ≤ ∑ j ∈ F a, P i j := by
        refine Finset.sum_le_sum fun j hj => ?_
        split_ifs with h
        · rw [sub_self]; exact hp _ _
        · rw [sub_zero]
          exact hs i j h ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hp i j)
  refine le_trans ?_ (Finset.sum_le_sum (s := F a) aux)
  rw [Finset.sum_const, nsmul_eq_mul]
  nlinarith [sq_nonneg (((F a).card : ℝ) - r), Nat.cast_nonneg (α := ℝ) (F a).card]

variable {k : ℕ} [NeZero k] {L : ℝ}

/-- Local coordinate, divided into half-unit bins. -/
def bins (L : ℝ) (k : ℕ) (x : Plane) : (Fin 2 → ZMod k) × (Fin 2 → ℕ) :=
  (boxOf L k x, fun i => ⌊2 * (x i - (boxOf L k x i).val * (L / k))⌋₊)

theorem in_box (hL : 0 < L) {x : Plane} (hx : x ∈ cell L) (i : Fin 2) :
    x i - (boxOf L k x i).val * (L / k) ∈ Ico (0 : ℝ) (L / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h0 : 0 ≤ ⌊x i * k / L⌋ := Int.floor_nonneg.mpr
    (div_nonneg (mul_nonneg (hx i).1 hk.le) hL.le)
  have h1 : ⌊x i * k / L⌋ < k := by
    rw [Int.floor_lt, div_lt_iff₀ hL]
    push_cast; nlinarith [(hx i).2]
  have h2 : ((boxOf L k x i).val : ℤ) = ⌊x i * k / L⌋ := by
    simp only [boxOf]; rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
  have h3 : ((boxOf L k x i).val : ℝ) = ⌊x i * k / L⌋ := by exact_mod_cast h2
  have h4 : x i * k / L * (L / k) = x i := by field_simp
  have h5 := mul_le_mul_of_nonneg_right (Int.floor_le (x i * k / L)) (div_pos hL hk).le
  have h6 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x i * k / L)) (div_pos hL hk)
  rw [h3]
  exact ⟨by linarith, by linarith⟩

def refinement (L : ℝ) {k : ℕ} (B : Finset (Fin 2 → ZMod k)) :=
  B ×ˢ Fintype.piFinset (fun _ : Fin 2 => Finset.range ⌈2 * (L / k)⌉₊)

theorem mem_refinement (hL : 0 < L) {x : Plane} (hx : x ∈ cell L)
    {B : Finset (Fin 2 → ZMod k)} (hb : boxOf L k x ∈ B) : bins L k x ∈ refinement L B := by
  refine Finset.mem_product.mpr ⟨hb, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
  have h := in_box (k := k) hL hx i
  exact (Nat.floor_lt (by linarith [h.1] : 0 ≤ 2 * (x i - (boxOf L k x i).val * (L / k)))).mpr
    ((mul_lt_mul_of_pos_left h.2 (by norm_num : (0 : ℝ) < 2)).trans_le (Nat.le_ceil _))

theorem diam_bin (hL : 0 < L) {x y : Plane} (hx : x ∈ cell L) (hy : y ∈ cell L)
    (he : bins L k x = bins L k y) : torusNorm L (x - y) ≤ 1 := by
  have hxy (i : Fin 2) : ‖(x - y) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    change boxOf L k x = boxOf L k y at h1
    have h3 := congrFun h2 i
    dsimp only [bins] at h3
    have h4 := (in_box (k := k) hL hx i).1
    have h5 := (in_box (k := k) hL hy i).1
    rw [h1] at h3 h4
    set X := 2 * (x i - (boxOf L k y i).val * (L / k)) with ex
    set Y := 2 * (y i - (boxOf L k y i).val * (L / k)) with ey
    have h6 : (⌊X⌋₊ : ℝ) = ⌊Y⌋₊ := by exact_mod_cast h3
    have hx1 := Nat.floor_le (by unfold X; linarith : 0 ≤ X)
    have hy1 := Nat.floor_le (by unfold Y; linarith : 0 ≤ Y)
    have hx2 := Nat.lt_floor_add_one X
    have hy2 := Nat.lt_floor_add_one Y
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have hnorm : ‖x - y‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith [hxy 0, hxy 1]
  refine (ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    (0 : Fin 2 → ℤ) : torusNorm L (x - y) ≤ ‖x - y + period L 0‖).trans ?_
  have hz : period L 0 = 0 := by ext; simp [period]
  simpa [hz] using hnorm

theorem refinement_size (ha : 1 ≤ L / k) (B : Finset (Fin 2 → ZMod k)) :
    ((refinement L B).card : ℝ) ≤ B.card * (9 * (L / k) ^ 2) := by
  have hb : (⌈2 * (L / k)⌉₊ : ℝ) ≤ 3 * (L / k) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * (L / k))]
  rw [refinement, Finset.card_product, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq
    (by ring)) (Nat.cast_nonneg _)

end BoseGas2D.Gas.Disk
