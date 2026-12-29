module

public import Bulk.PillarLoad

/-! # A low-energy track and a nearby clean tile in a sparse column -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

lemma select_line (hD : ∀ x, 0 ≤ D x) (hR : 0 < R)
    (h : 2*column R (loss A) d t u ≤ (R:ℝ)^2) :
    ∃ w : Lane R, Clear A d t u w ∧
      (R:ℝ)^2 * along D d t u w ≤ 2 * ∑ x ∈ grid K R, D x := by
  let S := univ.filter (Clear A d t u : Lane R → Prop)
  have he : (Sᶜ.card : ℝ) ≤ column R (loss A) d t u := by
    rw [← along_sum]
    refine (le_of_eq (by rw [sum_const,nsmul_eq_mul,mul_one] :
      (Sᶜ.card:ℝ) = ∑ _ ∈ Sᶜ, (1:ℝ))).trans ?_
    refine (sum_le_sum (s:=Sᶜ) (fun i hi => blocked (d:=d) (t:=t) (u:=u)
      (w:=i) (fun hx => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hx⟩)))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => along_nn (loss_nn _) _ _ _ _)
  have hc : (S.card:ℝ)+Sᶜ.card = (R:ℝ)^2 := by
    rw [← Nat.cast_add,card_add_card_compl]
    simp [Lane,pow_two]
  have hs : (R:ℝ)^2 ≤ 2*S.card := by linarith
  have hn : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0 < (S.card:ℝ) by nlinarith [show (0:ℝ)< R by positivity]))
  obtain ⟨w,hw,hh⟩ := exists_min_image S (along D d t u) hn
  have hb : ∑ _ ∈ S, along D d t u w ≤ ∑ x ∈ grid K R, D x := by
    refine (sum_le_sum (s:=S) hh).trans (le_trans ?_ (column_le hD d t u))
    rw [← along_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => along_nn hD _ _ _ _)
  rw [sum_const,nsmul_eq_mul] at hb
  exact ⟨w,(mem_filter.mp hw).2,by linarith only [hb,mul_le_mul_of_nonneg_right hs (along_nn hD d t u w)]⟩

lemma near_clean (hK : M < K)
    (h : column R (loss A) d t u ≤ (M:ℝ)) (i : Fin K) :
    ∃ l : Fin K, Clean R A (atLine d l t u) ∧ l.val ≤ i.val + M ∧ i.val ≤ l.val + M := by
  let a := min i.val (K-(M+1))
  let g : Fin (M+1) → Fin K := fun r => ⟨a+r.val,by unfold a;omega⟩
  have hI : Function.Injective g := by
    intro x y e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  let S := univ.image g
  have hs : S.card = M+1 := by rw [card_image_of_injective _ hI,card_univ,Fintype.card_fin]
  by_contra! hb
  have he : ∑ _ ∈ S, (1:ℝ) ≤ column R (loss A) d t u := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => load R (loss A)
      (atLine d i t u)) (subset_univ S) (fun _ _ _ => load_nn (loss_nn _) _ _))
    apply sum_le_sum
    intro l hl
    obtain ⟨r,_,rfl⟩ := mem_image.mp hl
    apply dirty
    intro hx
    have h₁ : (g r).val ≤ i.val+M := by dsimp [g,a];omega
    have h₂ : i.val ≤ (g r).val+M := by dsimp [g,a];omega
    exact (not_lt.mpr h₂) (hb _ hx h₁)
  rw [sum_const,nsmul_eq_mul,mul_one,hs,Nat.cast_add,Nat.cast_one] at he
  linarith

end Bulk.Pillars
