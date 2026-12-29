module

public import Bulk.RailPick

/-! # Permuting matched endpoints with equal grid divergences -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}


def renew (κ : Kept m M ↪ ι) (ρ : Perm (Kept m M)) (σ : Perm ι) :=
  σ * ρ.viaFintypeEmbedding κ

variable {ρ : Perm (Kept m M)}

lemma renew_at (κ : Kept m M ↪ ι) (ρ : Perm (Kept m M)) (σ : Perm ι) (t : Kept m M) :
    renew κ ρ σ (κ t) = σ (κ (ρ t)) := by
  rw [renew,Perm.mul_apply,Perm.viaFintypeEmbedding_apply_image]

lemma renew_out (hi : i ∉ Set.range κ) : renew κ ρ σ i = σ i := by
  rw [renew,Perm.mul_apply,Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi]

lemma Pick.on (h : Pick D π c κ) (ht : Allow D σ c (write κ a u)) (t : Kept m M) :
    D.start (κ t) ∧ D.stop (cellOf u t) (σ (κ t)) := by
  have he := ht (κ t) _ (h.paint t)
  unfold Valid at he
  rw [h.site_eq] at he
  exact he

lemma Pick.transfer (h : Pick D π c κ) (hr : ∀ t, cellOf u (ρ t) = cellOf v t)
    (hs : σ ∈ fiber D π c (write κ a u)) :
    renew κ ρ σ ∈ fiber D π c (write κ a v) := by
  obtain ⟨h₁,h₂⟩ := in_fiber.mp hs
  refine in_fiber.mpr ⟨?_,?_⟩
  · intro i hi
    have ht : i ∉ Set.range κ := by
      rintro ⟨t,rfl⟩
      simp [h.paint] at hi
    rw [renew_out ht,h₁ i hi]
  intro i d hd
  by_cases he : i ∈ Set.range κ
  · obtain ⟨t,rfl⟩ := he
    rw [h.paint] at hd
    obtain rfl := Option.some.inj hd
    rw [Valid,h.site_eq,renew_at,← hr]
    exact ⟨(h.on h₂ t).1,(h.on h₂ (ρ t)).2⟩
  have ht := h₂ i d hd
  rw [write_out he] at ht
  rw [renew_out he,write_out he]
  exact ht

end Bulk.Rail
