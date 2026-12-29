module

public import Bulk.FirthTruncate

/-! # Averaging the three bounds with no dependence on the grid size -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}

open Inshore (mesh)
variable {H₀ : Perm (Fin n) → Paths n j → ℝ≥0∞}


lemma part_invariant (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : ∀ π, Measurable (F π)) (r : ℕ) :
    part (mesh hv hL hT j) n (fun π Y => F π (roll π Y r)) = part (mesh hv hL hT j) n F := by
  rw [Inshore.sample hv hL hT (F:=fun π Y => F π (roll π Y r)) (fun π => (hf π).comp (shift_meas π r)),
    Inshore.sample hv hL hT hf]
  exact invariant hv hL T hf r

lemma average (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : ∀ π, Measurable (F π)) (hg : ∀ π, Measurable (G π)) (hh : ∀ π, Measurable (H₀ π))
    (h : ∀ π Y, (↑(j+1:ℕ):ℝ≥0∞) * F π Y ≤ (↑(j+1:ℕ):ℝ≥0∞) * G π Y +
      ∑ u : Fin (j+1), H₀ π (roll π Y u.val)) :
    sample hv hL T n j F ≤ sample hv hL T n j G + sample hv hL T n j H₀ := by
  let M := mesh hv hL hT j
  let E := fun u : Fin (j+1) => fun π Y => H₀ π (roll π Y u.val)
  have hs : ∑ u, part M n (E u) = ↑(j+1:ℕ)*part M n H₀ := by
    simp only [E,M,part_invariant hv hL hT hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Inshore.sample hv hL hT hf,← Inshore.sample hv hL hT hg,← Inshore.sample hv hL hT hh]
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ((j+1:ℕ):ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).mp
  rw [mul_add,← hs,part_sum M n E _ (fun i _ π => (hh π).comp (shift_meas π i.val)),
    part_mul _ _ _ (ENNReal.natCast_ne_top _),part_mul _ _ _ (ENNReal.natCast_ne_top _),
    ← part_add _ _ (fun π Y => (↑(j+1:ℕ):ℝ≥0∞)* G π Y) _ (fun π => measurable_const.mul (hg π))]
  exact part_mono _ h

lemma three (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : ∀ π, Measurable (F π)) (hg : ∀ π, Measurable (G π)) (hU : U ≠ ∞) (hV : V ≠ ∞) :
    sample hv hL T n j (fun π Y => U * F π Y + V * G π Y) =
      U * sample hv hL T n j F + V * sample hv hL T n j G := by
  rw [← Inshore.sample hv hL hT hf,← Inshore.sample hv hL hT hg,
    ← Inshore.sample hv hL hT (F:=fun π Y => U * F π Y + V * G π Y) (fun π => (measurable_const.mul (hf π)).add
      (measurable_const.mul (hg π))),part_mul _ _ _ hU,part_mul _ _ _ hV,
    part_add _ _ (fun π Y => U * F π Y) _ (fun π => measurable_const.mul (hf π))]

end Bulk.Firth
