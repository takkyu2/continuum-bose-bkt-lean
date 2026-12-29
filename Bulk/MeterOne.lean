module

public import Bulk.MeterOff

/-! # Separating the rows lost before and after the choice of a direction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}
open Rail
variable {ι : Type} [Fintype ι] [DecidableEq ι] {π : Perm ι} {D : Ω → Board ι k}
    {M c : ℕ} {r : ℝ} {U V : ℝ≥0∞} {I S : Finset (Vertex k)}


lemma one {D₀ : Board ι k} (h : Bounded D₀ r)
    (hq : 0 ≤ q) (ht : Route.Tail M c r q) (S : Finset (Vertex k)) (G : Vertex k → Prop)
    (hs : U ≠ 0 → ∀ x ∈ S, ¬G x → Supply D₀ π c x) :
    U * ENNReal.ofReal (bits D₀ r π M (vacant S)) ≤
      ∑ I ∈ S.powerset, ENNReal.ofReal q ^ (S \ I).card *
        (if ∀ x ∈ I, G x then U else 0) := by
  by_cases he : U = 0
  · simp [he]
  let I := S.filter G
  have hI : I ⊆ S := filter_subset _ _
  have hr : ∀ x ∈ S \ I, Supply D₀ π c x := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    exact hs he x hu fun hg => hv (mem_filter.mpr ⟨hu,hg⟩)
  have hh : bits D₀ r π M (vacant S) ≤ q^(S \ I).card := by
    refine le_trans ?_ (h.sparse ht _ hr)
    exact (h.law π).chance_mono
      (p:=fun b => ∀ x ∈ S, ∀ d : Dir, flag D₀ π M b (x,d) = true)
      (fun _ hu x hx => hu x (mem_sdiff.mp hx).1)
  refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_powerset.mpr hI))
  rw [ite_eq_left (show ∀ x ∈ I, G x from fun _ hx => (mem_filter.mp hx).2),
    mul_comm U,← ENNReal.ofReal_pow hq]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hh) _

end Bulk.Meter
