module

public import Bulk.RailBound
public import Bulk.ChoicePerm

/-! # A single unmatched endpoint between two prescribed cells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spur
open Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}
variable {x y : Vertex k} {s : ℝ}


def Break (D : Board ι k) (c : ι → Paint) (a : ι → Bool) (x y : Vertex k)
    (σ : Perm ι) (i : ι) : Prop :=
  D.start i ∧ D.stop x (σ i) ∧ (∃ d, c i = some d ∧ site D i d (a i) = y) ∧
    ∀ j, j ≠ i → ∀ d, c j = some d → Valid D j (σ j) d (a j)

def opened (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool)
    (x y : Vertex k) : Finset (Perm ι × ι) :=
  univ.filter fun t => Same c π t.1 ∧ Break D c a x y t.1 t.2

def wins (D : Board ι k) (π : Perm ι) (c : ι → Paint) (a : ι → Bool)
    (x y : Vertex k) : ℝ :=
  mark ((fiber D π c a).card ≤ (opened D π c a x y).card)

lemma win_eq : wins D π c a x y = 0 ∨ wins D π c a x y = 1 := by
  unfold wins mark
  split <;> simp

lemma inject_open (h : Pick D π c κ) (t : Kept m M) (ht : cellOf u t = x)
    (ρ : Perm (Kept m M)) (hr : ∀ l, Function.update (cellOf u) t y (ρ l) = cellOf v l)
    (hs : σ ∈ fiber D π c (write κ a u)) :
    (renew κ ρ σ,κ (ρ.symm t)) ∈ opened D π c (write κ a v) x y := by
  obtain ⟨h₁,h₂⟩ := in_fiber.mp hs
  refine mem_filter.mpr ⟨mem_univ _,?_,(h.on h₂ _).1,?_,⟨_,h.paint _,?_⟩,?_⟩
  · intro i hi
    have hj : i ∉ Set.range κ := by
      rintro ⟨l,rfl⟩
      simp [h.paint] at hi
    exact (h₁ i hi).trans (renew_out hj).symm
  · change D.stop x (renew κ ρ σ (κ (ρ.symm t)))
    rw [renew_at,Equiv.apply_symm_apply,← ht]
    exact (h.on h₂ t).2
  · change site D (κ (ρ.symm t)) _ _ = y
    rw [h.site_eq,← hr,Equiv.apply_symm_apply,Function.update_self]
  intro i hi d hd
  change Valid D i (renew κ ρ σ i) d _
  by_cases he : i ∈ Set.range κ
  · obtain ⟨l,rfl⟩ := he
    rw [h.paint] at hd
    obtain rfl := Option.some.inj hd
    have hl : ρ l ≠ t := fun h' => hi (congrArg κ (ρ.apply_eq_iff_eq_symm_apply.mp h'))
    rw [Valid,h.site_eq,renew_at,← hr,Function.update_of_ne hl]
    exact ⟨(h.on h₂ l).1,(h.on h₂ (ρ l)).2⟩
  have ht' := h₂ i d hd
  rw [write_out he] at ht'
  rw [renew_out he,write_out he]
  exact ht'

lemma shift (h : Pick D π c κ) (hne : x ≠ y)
    (he : divergence (current m v) = divergence (current m u) + Pi.single x 1 - Pi.single y 1) :
    (fiber D π c (write κ a u)).card ≤ (opened D π c (write κ a v) x y).card := by
  obtain ⟨t,ht,ρ,hr⟩ := exists_perm_of_divergence_add hne he
  apply card_le_card_of_injOn (fun σ => (renew κ ρ σ,κ (ρ.symm t)))
  · exact fun σ hs => inject_open h t ht ρ hr hs
  intro σ _ τ _ heq
  exact mul_right_cancel (congrArg Prod.fst heq : renew κ ρ σ = renew κ ρ τ)

end Bulk.Spur
