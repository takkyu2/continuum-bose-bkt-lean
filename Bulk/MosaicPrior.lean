module

public import Bulk.NetDefs
public import Bulk.HalfToggle

/-! # Previous visits to a source under an exchange of outputs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Mosaic

variable {v : ι → V} {w : Perm ι → ℝ} {i r t u : ι} {π : Perm ι}

def Level (v : ι → V) (P : Finset ι) := ∀ i ∈ P, ∀ j ∈ P, v i = v j

omit [Fintype ι] in
lemma red_swap (hr : r ∈ P) (ht : t ∈ P) (h : Red π P T u) :
    Red (swap r t * π) P T (swap r t u) := by
  induction h with
  | start a ha => exact .start _ ha
  | pass a ha _ ih =>
    rw [swap_apply_of_ne_of_ne (show a ≠ r by rintro rfl;exact ha hr)
      (show a ≠ t by rintro rfl;exact ha ht)] at ih
    exact .pass _ ha ih

omit [Fintype ι] in
lemma ink_swap (hr : r ∈ P) (ht : t ∈ P) (T : Finset ι) (π : Perm ι) (i : ι) :
    ink (swap r t * π) P T (swap r t i) = ink π P T i := by
  have h : Red (swap r t * π) P T (swap r t i) ↔ Red π P T i :=
    ⟨fun h => by simpa [← mul_assoc] using red_swap hr ht h,red_swap hr ht⟩
  simp only [ink,h]

lemma prior (π : Perm ι) (hi : i ∈ P) : ∃ r ∈ P, Red π P {r} i := by
  let d := fun r : P => r.val
  have hd : Function.Injective d := Subtype.val_injective
  obtain ⟨σ,hσ⟩ := Flock.order_exists π hd
  let r := σ.symm ⟨i,hi⟩
  have ht := hσ r
  have hp : Flock.pins d = P := by ext; simp [Flock.pins,d]
  rw [hp,show σ r = ⟨i,hi⟩ from σ.apply_symm_apply _] at ht
  exact ⟨d r,r.property,ht⟩

lemma prior_sum (π : Perm ι) (hi : i ∈ P) : ∑ r ∈ P, ink π P {r} i = 1 := by
  obtain ⟨r,hr,h⟩ := prior π hi
  rw [Finset.sum_eq_single_of_mem r hr]
  · simp [ink,h]
  intro t ht hne
  exact ite_eq_right (fun h' => hne (Flock.origin hr ht h' h))

lemma swap_avg (hu : UniformAt v w) (h : Level v P) (hr : r ∈ P) (ht : t ∈ P)
    (F : Perm ι → ℝ) :
    avg w F = avg w (fun π => F (swap r t * π)) := by
  have he : frame w (swap r t) = w := funext (hu _ _ (h r hr t ht))
  rw [← avg_frame,he]

lemma loopback (hw : UnitLaw w) (hu : UniformAt v w) (h : Level v P) (hi : i ∈ P) :
    (P.card:ℝ) * avg w (fun π => ink π P {i} i) = 1 := by
  have hh (t) (ht : t ∈ P) :
      avg w (fun π => ink π P {i} i) = avg w (fun π => ink π P {i} t) := by
    rw [swap_avg hu h hi ht]
    simp_rw [show ∀ π, ink (swap i t * π) P {i} i = ink π P {i} t from
      fun π => by simpa using ink_swap hi ht {i} π t]
  have he := Finset.sum_congr (s₁:=P) rfl hh
  rw [Finset.sum_const,nsmul_eq_mul,← avg_sum w P (fun t π => ink π P {i} t)] at he
  simpa only [ink_sum _ (Finset.singleton_subset_iff.mpr hi),Finset.card_singleton,
    Nat.cast_one,hw.const] using he

end Mosaic
end Bulk.Net
