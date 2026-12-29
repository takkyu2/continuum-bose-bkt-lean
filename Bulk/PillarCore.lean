module

public import Bulk.PillarRoute

/-! # A large core with an oscillation bound for arbitrary local energies -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def Stable (A : Point → Prop) (G C : Finset Point) (B : ℝ) :=
  C ⊆ G ∧ 63 * G.card ≤ 64 * C.card ∧ (∀ z ∈ C, A z) ∧
    ∀ f D : Point → ℝ, (∀ x, 0 ≤ D x) → Local (fun z => z ∈ C) f D →
      ∀ x ∈ C, ∀ y ∈ C, (f x - f y)^2 ≤ B * ∑ z ∈ G, D z

theorem stable (s : Sizes K R M) (hM : 0 < M)
    (he : 1024 * ∑ x ∈ grid K R, loss A x ≤ (M:ℝ)*K^2) :
    ∃ C, Stable A (grid K R) C (9072*R*(M+1:ℝ)) := by
  obtain ⟨p,hp⟩ := abundant hM s.height he
  let reachable (x : Point) := ∃ q ∈ Targets R M A p, road R A p q x
  let C := (grid K R).filter reachable
  have join (q : Cell K) (hq : q ∈ Targets R M A p) (z) (hz : road R A p q z) :
      z ∈ C := mem_filter.mpr ⟨(road_safe hz).1,q,hq,hz⟩
  refine ⟨C,filter_subset _ _,?_,?_,?_⟩
  · let S := (Targets R M A p) ×ˢ (univ : Finset (Cell R))
    have hs : S.image (fun z => tile z.1 z.2) ⊆ C := by
      intro x hx
      obtain ⟨⟨q,a⟩,h,rfl⟩ := mem_image.mp hx
      exact join _ (mem_product.mp h).1 _ (road_end (mem_product.mp h).1 a)
    have hh := card_le_card hs
    rw [card_image_of_injective _ (tile_inj _ _)] at hh
    unfold S at hh
    rw [card_product,card_univ,cell_card] at hh
    rw [grid_card,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hp).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh)
  · intro x hx
    obtain ⟨q,_,h⟩ := (mem_filter.mp hx).2
    exact (road_safe h).2
  · intro f D hD hf x hx y hy
    let a : Fin R := ⟨0,s.pos⟩
    have h (z) (hz : z ∈ C) : (f (tile p (a,a,a)) - f z)^2 ≤
        2268 * R * (M+1:ℝ) * ∑ z ∈ grid K R, D z := by
      obtain ⟨q,hq,hz⟩ := (mem_filter.mp hz).2
      exact road_cost s hD hf hq (join q hq) hz _
    have hl := h x hx
    rw [sq_sub_comm] at hl
    linarith only [hl,h y hy,two_step (f x) (f (tile p (a,a,a))) (f y)]

end Bulk.Pillars
