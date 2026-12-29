module

public import Bulk.PillarDetour

/-! # Resistance bound uniform over an entire column with holes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

structure Sizes (K R M : ℕ) : Prop where
  pos : 0 < R
  height : M < K
  area : 2*M ≤ R^2
  span : K ≤ (M+1)*R^2

lemma tube_cost (s : Sizes K R M) (h : column R (loss A) d t u ≤ (M:ℝ))
    (hD : ∀ z, 0 ≤ D z) (hf : Local (fun z => z ∈ I) f D)
    (hi : ∀ z, tube R A d t u z → z ∈ I)
    {x y : Point} (hx : tube R A d t u x) (hy : tube R A d t u y) :
    (f x - f y)^2 ≤ 252*R*(M+1:ℝ) * ∑ z ∈ grid K R, D z := by
  have hR := s.pos
  have ha : 2*(M:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast s.area
  obtain ⟨w,hw,hw'⟩ := select_line hD hR (d:=d) (A:=A) (t:=t) (u:=u) (by linarith)
  obtain ⟨l,hl⟩ := to_lane hD hf hi s.height hR h x hx w
  obtain ⟨k,hk⟩ := to_lane hD hf hi s.height hR h y hy w
  rw [sq_sub_comm] at hk
  have hmid : (f (track d t u w l) - f (track d t u w k))^2 ≤
      4*R*(M+1:ℝ) * ∑ z ∈ grid K R, D z := by
    refine (track_cost hD hf hi hw k l (B:=K*R) (by omega) (by omega)).trans ?_
    have hs : (K:ℝ) ≤ (M+1:ℝ)*R^2 := by exact_mod_cast s.span
    push_cast
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ (R:ℝ)*along D d t u w from
      mul_nonneg (by positivity) (along_nn hD _ _ _ _))
    linarith only [he,mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (R:ℝ)*(M+1:ℝ))]
  linarith only [hl,hk,hmid,three_step (f x) (f (track d t u w l))
    (f (track d t u w k)) (f y)]

end Bulk.Pillars
