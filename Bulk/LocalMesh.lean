module

public import Bulk.Occupancy

/-! # A variable mesh in each coarse box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal



open Soft Set
variable {k : ℕ} [NeZero k] {L d : ℝ}

def part (d L : ℝ) (k : ℕ) (x : Space) : (Fin 3 → ZMod k) × (Fin 3 → ℕ) :=
  (boxOf L k x, fun i => ⌊d * (x i - (boxOf L k x i).val * (L / k))⌋₊)

def mesh (d L : ℝ) {k : ℕ} (B : Finset (Fin 3 → ZMod k)) :=
  B ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.range ⌈d * (L / k)⌉₊)

theorem mem_mesh (hd : 0 < d) (hL : 0 < L) {x : Space} (hx : x ∈ cell L)
    {B : Finset (Fin 3 → ZMod k)} (hb : boxOf L k x ∈ B) : part d L k x ∈ mesh d L B := by
  refine Finset.mem_product.mpr ⟨hb, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
  have h := in_box (k := k) hL hx i
  exact (Nat.floor_lt (mul_nonneg hd.le h.1)).mpr
    ((mul_lt_mul_of_pos_left h.2 hd).trans_le (Nat.le_ceil _))

theorem diam (hd : 0 < d) (hL : 0 < L) {x y : Space} (hx : x ∈ cell L) (hy : y ∈ cell L)
    (he : part d L k x = part d L k y) : ‖x - y‖ < 2/d := by
  have hxy (i : Fin 3) : ‖(x - y) i‖ ^ 2 ≤ (1 / d : ℝ) ^ 2 := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp he
    change boxOf L k x = boxOf L k y at h1
    have h3 := congrFun h2 i
    dsimp only [part] at h3
    have h4 := (in_box (k := k) hL hx i).1
    have h5 := (in_box (k := k) hL hy i).1
    rw [h1] at h3 h4
    set X := d * (x i - (boxOf L k y i).val * (L / k)) with ex
    set Y := d * (y i - (boxOf L k y i).val * (L / k)) with ey
    have h6 : (⌊X⌋₊ : ℝ) = ⌊Y⌋₊ := by exact_mod_cast h3
    have hx1 := Nat.floor_le (by unfold X;exact mul_nonneg hd.le h4 : 0 ≤ X)
    have hy1 := Nat.floor_le (by unfold Y;exact mul_nonneg hd.le h5 : 0 ≤ Y)
    have hx2 := Nat.lt_floor_add_one X
    have hy2 := Nat.lt_floor_add_one Y
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀ hd).mpr ?_) 2
    rw [← abs_of_pos hd,← abs_mul,abs_le]
    constructor <;> linarith
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    show (2/d)^2 = 4*(1/d)^2 by ring]
  linarith [hxy 0,hxy 1,hxy 2,show 0 < (1/d)^2 by positivity]

omit [NeZero k] in
theorem mesh_size (hd : 0 < d) (ha : 1 ≤ L / k) (B : Finset (Fin 3 → ZMod k)) :
    ((mesh d L B).card : ℝ) ≤ B.card * ((d+1)^3 * (L / k) ^ 3) := by
  have hb : (⌈d * (L / k)⌉₊ : ℝ) ≤ (d+1) * (L / k) := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hd.le (zero_le_one.trans ha))]
  rw [mesh, Finset.card_product, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3).trans_eq
    (mul_pow _ _ _)) (Nat.cast_nonneg _)

end Bulk.Local
