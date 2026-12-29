module

public import Bulk.RailTransfer

/-! # The displacement changes by the discrete current transport -/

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


variable {ρ : Perm (Kept m M)}

lemma Pick.component (h : Pick D π c κ) (A : Reading D z)
    (ht : Allow D σ c (write κ a u)) (t : Kept m M) :
    A.cost (κ t) (σ (κ t)) =
      A.entry (κ t) + point z (cellStep t.1.1.2 (u t.1.1 t.1.2)) / k +
        A.exit (cellOf u t) (σ (κ t)) := by
  rw [A.split _ _ _ _ (ht _ _ (h.paint t)),h.site_eq,move,write_at,Equiv.apply_symm_apply]

lemma Pick.shift (h : Pick D π c κ) (A : Reading D z)
    (hr : ∀ t, cellOf u (ρ t) = cellOf v t) (hs : σ ∈ fiber D π c (write κ a u)) :
    reading A (renew κ ρ σ) - reading A σ =
      Phase.flux z (current m v) - Phase.flux z (current m u) := by
  have h₁ := (in_fiber.mp hs).2
  have h₂ := (in_fiber.mp (h.transfer hr hs)).2
  unfold reading
  rw [← sum_sub_distrib,← sum_subset (subset_univ (univ.map κ)),sum_map,flux_eq,flux_eq]
  · simp only [h.component A h₁,h.component A h₂]
    simp only [renew_at,← hr]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    rw [Equiv.sum_comp ρ (fun t => A.exit (cellOf u t) (σ (κ t)))]
    ring
  intro i _ hi
  have hh : i ∉ Set.range κ := by simpa [Set.mem_range] using hi
  rw [renew_out hh,sub_self]

lemma renew_inj (κ : Kept m M ↪ ι) (ρ : Perm (Kept m M)) :
    Function.Injective (renew κ ρ) := fun _ _ he => mul_right_cancel he

lemma Pick.size (h : Pick D π c κ) (a : ι → Bool)
    (hr : ∀ t, cellOf u (ρ t) = cellOf v t) :
    (fiber D π c (write κ a u)).card = (fiber D π c (write κ a v)).card := by
  have h₁ : ∀ t, cellOf v (ρ.symm t) = cellOf u t := fun t => by rw [← hr,ρ.apply_symm_apply]
  exact le_antisymm
    (card_le_card_of_injOn (renew κ ρ) (fun _ hs => h.transfer hr hs) (renew_inj ..).injOn)
    (card_le_card_of_injOn (renew κ ρ.symm) (fun _ hs => h.transfer h₁ hs) (renew_inj ..).injOn)

end Bulk.Rail
