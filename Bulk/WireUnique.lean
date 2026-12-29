module

public import Bulk.WireLocal
public import Bulk.WireAverage

/-! # Uniqueness of the local routing law with prescribed heads -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {u w : Perm ι → ℝ} {σ : Perm ι}

omit [Fintype ι] in
lemma swap_label (v : ι → V) (a b : ι) (h : v a = v b) (i : ι) : v (swap a b i) = v i := by
  simp only [swap_apply_def]
  split_ifs <;> grind

lemma UniformAt.equal (hw : UniformAt v w) {π : Perm ι} (h : ∀ i, v (π i) = v (σ i)) :
    w π = w σ := by
  suffices ∀ S : Finset ι, ∀ τ : Perm ι, (∀ i, v (τ i) = v (σ i)) →
      (∀ i ∉ S, τ i = σ i) → w τ = w σ from
    this Finset.univ π h (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro τ _ he
    have hτ : τ = σ := by ext i; exact he i (by simp)
    rw [hτ]
  | @insert i S hi ih =>
    intro τ hh he
    rw [← hw _ _ (hh i) τ]
    refine ih _ (fun j => (swap_label _ _ _ (hh i) _).trans (hh j)) ?_
    intro j hj
    by_cases heq : j = i
    · subst j; simp
    · have e := he j (by simp [heq,hj])
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne (τ.injective.ne heq) (by rw [e];exact σ.injective.ne heq),e]

lemma UnitLaw.unique (hu : UnitLaw u) (hw : UnitLaw w) (huv : UniformAt v u)
    (hwv : UniformAt v w) (fu : Fixed v u σ) (fw : Fixed v w σ) : u = w := by
  have he (π τ : Perm ι) : u π * w τ = w π * u τ := by
    by_cases hp : ∀ i, v (π i) = v (σ i)
    · by_cases ht : ∀ i, v (τ i) = v (σ i)
      · rw [huv.equal hp,huv.equal ht,hwv.equal hp,hwv.equal ht,mul_comm]
      · have ht1 : u τ = 0 := Classical.byContradiction fun hn => ht (fu _ hn)
        have ht2 : w τ = 0 := Classical.byContradiction fun hn => ht (fw _ hn)
        rw [ht1,ht2,mul_zero,mul_zero]
    · have hp1 : u π = 0 := Classical.byContradiction fun hn => hp (fu _ hn)
      have hp2 : w π = 0 := Classical.byContradiction fun hn => hp (fw _ hn)
      rw [hp1,hp2,zero_mul,zero_mul]
  ext π
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun τ _ => he π τ
  simpa only [← Finset.mul_sum,hu.prob,hw.prob,mul_one] using h

end Bulk.Wire
