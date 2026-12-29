module

public import Bulk.PillarInside
public import Bulk.PillarPick

/-! # On any track a nearby tile provides access to the least expensive one -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}
  {x y : Point} {w : Lane R}

variable (hD : ∀ x, 0 ≤ D x) (hf : Local (fun x => x ∈ I) f D)
  (hi : ∀ x, tube R A d t u x → x ∈ I)

include hD hf hi

lemma track_cost (hw : Clear A d t u w) (l k : Fin (K*R)) {B : ℕ}
    (hl : k.val ≤ l.val+B) (hk : l.val ≤ k.val+B) :
    (f (track d t u w k) - f (track d t u w l))^2 ≤ 2 * B * along D d t u w := by
  refine segment (f:=fun i => f (track d t u w i)) (D:=fun i => D (track d t u w i))
    (fun _ => hD _) ?_ _ _ hl hk
  intro i j he
  rw [← track_step d t u w he]
  exact hf _ _ (hi _ (Or.inr ⟨w,hw,i,rfl⟩))
    (by rw [track_step d t u w he];exact hi _ (Or.inr ⟨w,hw,j,rfl⟩))

lemma to_tile (hK : M < K) (h : column R (loss A) d t u ≤ (M:ℝ)) (hx : tube R A d t u x) :
    ∃ i : Fin K, Clean R A (atLine d i t u) ∧ ∃ a : Cell R,
    (f x - f (tile (atLine d i t u) a))^2 ≤
      2*R*(M+1:ℝ) * ∑ z ∈ grid K R, D z := by
  have hn : 0 ≤ ∑ z ∈ grid K R, D z := sum_nonneg fun _ _ => hD _
  rcases hx with ⟨i,hc,a,rfl⟩ | ⟨w,hw,l,rfl⟩
  · exact ⟨i,hc,a,by rw [sub_self,zero_pow (by decide)];positivity⟩
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective l
  obtain ⟨j,hj,h₁,h₂⟩ := near_clean hK h i
  refine ⟨j,hj,atLine d r w.1 w.2,?_⟩
  rw [← track_tile]
  have hh {i j : Fin K} (e : i.val ≤ j.val + M) :
      (finProdFinEquiv (i,r)).val ≤ (finProdFinEquiv (j,r)).val + R*M := by
    change r.val + R*i.val ≤ r.val + R*j.val + R*M
    rw [add_assoc,← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left R e) _
  refine (track_cost hD hf hi hw _ _ (hh h₂) (hh h₁)).trans ?_
  push_cast
  exact mul_le_mul (by nlinarith) (along_le hD _ _ _ _) (along_nn hD _ _ _ _) (by positivity)

lemma to_lane (hK : M < K) (hR : 0 < R) (h : column R (loss A) d t u ≤ (M:ℝ))
    (x : Point) (hx : tube R A d t u x) (w : Lane R) :
    ∃ l, (f x - f (track d t u w l))^2 ≤
      40*R*(M+1:ℝ) * ∑ z ∈ grid K R, D z := by
  obtain ⟨i,hc,a,ha⟩ := to_tile hD hf hi hK h hx
  let r : Fin R := ⟨0,hR⟩
  refine ⟨finProdFinEquiv (i,r),?_⟩
  rw [track_tile]
  have hi' (b : Cell R) : tile (atLine d i t u) b ∈ I :=
    hi _ (Or.inl ⟨i,hc,b,rfl⟩)
  have hb := tile_energy hD hf hi' a (atLine d r w.1 w.2)
  have hn : 0 ≤ ∑ z ∈ grid K R, D z := sum_nonneg fun _ _ => hD _
  refine (two_step _ (f (tile (atLine d i t u) a)) _).trans ?_
  linarith only [ha,hb,show 0 ≤ (R:ℝ)*M*∑ z ∈ grid K R, D z by positivity]

end Bulk.Pillars
