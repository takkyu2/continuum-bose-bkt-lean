module

public import Bulk.BlockScale

/-! # Choosing the contraction for a prescribed growth rate of point counts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b j : ℕ} {M : Mask} {x y : Point} {a q : ℝ} {f D : Point → ℝ}

structure Wide (b : ℕ) (a : ℝ) : Prop where
  growth : 1 ≤ a
  width : 960 * a ≤ b

lemma Wide.size (h : Wide b a) : 24 ≤ b := by
  have h' : (24 : ℝ) ≤ b := by linarith [h.growth,h.width]
  exact_mod_cast h'

lemma Wide.pos (h : Wide b a) : 0 < a := zero_lt_one.trans_le h.growth

def rate (a : ℝ) := 1 / (4*a)

def fee (b : ℕ) (a : ℝ) := 18 * b * a

lemma Wide.rate_pos (h : Wide b a) : 0 < rate a := by
  unfold rate; have := h.pos; positivity

lemma Wide.rate_ge (h : Wide b a) : 240 ≤ (b:ℝ) * rate a := by
  rw [rate, ← mul_div_assoc, le_div_iff₀ (by have := h.pos; positivity)]
  linarith [h.width]

lemma Wide.fee_pos (h : Wide b a) : 0 < fee b a := by
  have h' : 0 < b := by have := h.size;omega
  have := h.pos
  unfold fee; positivity

lemma Thick.next (ht : Thick b M) (hb : Wide b a)
    (hn : ∀ z, 0 ≤ D z) (h : Local (M 0) f D)
    (hx : M (j+1) x) (hy : y ∈ Node b x) (hy' : M j y) :
    (field b M f j y - field b M f (j+1) x)^2 ≤
      18 * b * (rate a)^j * total b D (j+1) x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  have hi : i ∈ row b M j x := mem_row.mpr hy'
  have he := ((ht.coarse hb.size hb.rate_ge hn h j).block b x).close_point
    (fun _ => mul_nonneg (pow_nonneg hb.rate_pos.le _) (total_nn hn _ _ _))
    (ht _ _ hx) hb.size hi
  rw [← Finset.mul_sum,← total_succ,← mul_assoc] at he
  exact he

lemma spread_scalar {t z w K e : ℝ} (hb : Wide b a)
    (hw : 0 ≤ w) (hK : 0 ≤ K) (_he : 0 ≤ e)
    (hw' : w ≤ K * a^(j+1)) (hz : z^2 ≤ 18*b*(rate a)^j * e) :
    t * (w * |z|) ≤ (1/2:ℝ)^j * (t^2 * w + fee b a * K * e) := by
  have h1 : t * |z| ≤ (1/2:ℝ)^j * t^2 + (2:ℝ)^j * z^2 := by
    have hx := mul_nonneg (show 0 ≤ (1/2:ℝ)^j by positivity)
      (sq_nonneg (t - 2^j * |z|))
    have hy : (1/2:ℝ)^j * (2:ℝ)^j = 1 := by rw [← mul_pow];norm_num
    rw [sub_sq,mul_pow,sq_abs] at hx
    have hnn : 0 ≤ (1/2:ℝ)^j * t^2 + 2^j * z^2 := by positivity
    linarith only [hx,hnn,congrArg (fun k => k * t * |z|) hy,
      congrArg (fun k => k * 2^j * z^2) hy]
  have h2 : w * (2^j * z^2) ≤ (1/2:ℝ)^j * (fee b a * K * e) := by
    refine le_trans (mul_le_mul hw'
      (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity)
      (mul_nonneg hK (pow_nonneg hb.pos.le _))) ?_
    have heq : (1/2:ℝ) = a * 2 * rate a := by unfold rate; have := hb.pos; field_simp;norm_num
    rw [heq,mul_pow,mul_pow,pow_succ]
    unfold fee
    exact le_of_eq (by ring)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hw]

end Bulk.Block
