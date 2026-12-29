module

public import Bulk.RouteLaw

/-! # Both sets of output exchanges preserve the law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {V W : Type*} {f : ι → V} {g : ι → W}

omit [Fintype ι] in
lemma left_swap (π α β : Perm ι) (i k : ι) :
    swap (inl i) (inl k) * doubled π α β = doubled π (swap i k * α) β := by
  ext (t|t)
  · simp [swap_apply_def]
  · simp [swap_apply_def,apply_ite (Sum.inl (β := ι))]

omit [Fintype ι] in
lemma right_swap (π α β : Perm ι) (i k : ι) :
    swap (inr i) (inr k) * doubled π α β = doubled π α (swap i k * β) := by
  ext (t|t)
  · simp [swap_apply_def,apply_ite (Sum.inr (α := ι))]
  · simp [swap_apply_def]

lemma shuffle_avg {i k : ι} (he : f i = f k) (u : Perm ι → ℝ) :
    avg (shuffle f) (fun α => u (swap i k * α)) = avg (shuffle f) u := by
  unfold avg
  rw [← Equiv.sum_comp (Equiv.mulLeft (swap i k)) (fun α => shuffle f α * u α)]
  simp only [Equiv.coe_mulLeft,shuffle_mul (keeps_swap he)]

omit [Fintype ι] in
lemma swap_test {τ σ : Perm (ι ⊕ ι)} (a b : ι ⊕ ι) :
    swap a b * τ = σ ↔ τ = swap a b * σ := by
  rw [← eq_inv_mul_iff_mul_eq,swap_inv]

lemma route_uniform (π : Perm ι) (f : ι → V) (g : ι → W) :
    UniformAt (start f g) (routeLaw π f g) := by
  rintro (i|i) (k|k) he τ <;> simp only [start,Sum.map_inl,Sum.map_inr,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he
  · unfold routeLaw
    simp_rw [swap_test,left_swap]
    exact shuffle_avg he (fun α => avg (shuffle g) fun β => mark (τ = doubled π α β))
  · unfold routeLaw
    simp_rw [swap_test,right_swap]
    exact congrArg (avg (shuffle f)) (funext fun α =>
      shuffle_avg he (fun β => mark (τ = doubled π α β)))

end Bulk.Route
