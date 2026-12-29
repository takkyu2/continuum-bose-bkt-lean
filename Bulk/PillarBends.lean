module

public import Bulk.PillarDamage

/-! # A single base tile reaches most tiles by three changes of coordinate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def first {α : Type} (p q : Tri α) : Tri α := (q.1,p.2)
def last {α : Type} (p q : Tri α) : Tri α := (q.1,q.2.1,p.2.2)

def swapX (K : ℕ) : Cell K × Cell K ≃ Cell K × Cell K where
  toFun x := (first x.1 x.2,first x.2 x.1)
  invFun x := (first x.1 x.2,first x.2 x.1)
  left_inv _ := rfl
  right_inv _ := rfl

def swapXY (K : ℕ) : Cell K × Cell K ≃ Cell K × Cell K where
  toFun x := (last x.1 x.2,last x.2 x.1)
  invFun x := (last x.1 x.2,last x.2 x.1)
  left_inv _ := rfl
  right_inv _ := rfl

def toll (R M : ℕ) (A : Point → Prop) (p q : Cell K) :=
  cost R M A p + cost R M A (first p q) + cost R M A (last p q) + cost R M A q

lemma toll_sum : ∑ p : Cell K, ∑ q, toll R M A p q =
    (K:ℝ)^3 * (4 * ∑ p : Cell K, cost R M A p) := by
  have h (e : Cell K × Cell K ≃ Cell K × Cell K) :=
    e.sum_comp (fun x => cost R M A x.1)
  have h₁ := h (swapX K)
  have h₂ := h (swapXY K)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun x : Cell K × Cell K => cost R M A x.1)] at h₁ h₂
  change ∑ p : Cell K, ∑ q, cost R M A (first p q) = ∑ p : Cell K, ∑ _q : Cell K, cost R M A p at h₁
  change ∑ p : Cell K, ∑ q, cost R M A (last p q) = ∑ p : Cell K, ∑ _q : Cell K, cost R M A p at h₂
  simp only [toll,sum_add_distrib,h₁,h₂,sum_const,card_univ,cell_card,nsmul_eq_mul,
    Nat.cast_pow,← Finset.mul_sum]
  ring

def Targets (R M : ℕ) (A : Point → Prop) (p : Cell K) :=
  univ.filter (fun q => toll R M A p q < (M:ℝ))

lemma abundant (hM : 0 < M) (h : M < K)
    (he : 1024 * ∑ x ∈ grid K R, loss A x ≤ (M:ℝ)*K^2) :
    ∃ p : Cell K, 63 * K^3 ≤ 64 * (Targets R M A p).card := by
  have hK : 0 < K := by omega
  let : NeZero K := ⟨by omega⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image univ
    (fun p : Cell K => ∑ q, toll R M A p q) univ_nonempty
  have ht : ∑ q, toll R M A p q ≤ 4 * ∑ q : Cell K, cost R M A q := by
    have ha := sum_le_sum hm
    rw [sum_const,nsmul_eq_mul,card_univ,cell_card,Nat.cast_pow,toll_sum] at ha
    exact le_of_mul_le_mul_left ha (by positivity)
  let U := Targets R M A p
  have hb : (Uᶜ.card:ℝ)*M ≤ ∑ q, toll R M A p q := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=Uᶜ) (f:=fun _ => (M:ℝ)) (g:=toll R M A p)
      (fun q hq => le_of_not_gt fun h' => mem_compl.mp hq (mem_filter.mpr ⟨mem_univ _,h'⟩))).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => ?_)
    exact add_nonneg (add_nonneg (add_nonneg (cost_nn _) (cost_nn _)) (cost_nn _)) (cost_nn _)
  have hc : 64*(Uᶜ.card:ℝ) ≤ (K:ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < M)
    linarith only [hb,ht,cost_sum (A:=A) (R:=R) h.le,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K)]
  have hg : 64*Uᶜ.card ≤ K^3 := by exact_mod_cast hc
  have hv := card_add_card_compl U
  rw [cell_card] at hv
  exact ⟨p,by change 63*K^3 ≤ 64*U.card;omega⟩

end Bulk.Pillars
