module

public import Bulk.FirthAverage

/-! # Comparing the initial-time loss with three sampled tests -/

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


lemma charge (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hp : 0 < s) (hx : 0 < x) (hs : 1 ≤ s*x) (hα : 0 ≤ α)
    (π : Perm (Fin n)) (Y : Paths n j) :
    (↑(j+1:ℕ):ℝ≥0∞) * Quay.lift (loss L R x O q) π Y ≤
      (↑(j+1:ℕ):ℝ≥0∞) * (fac (α*(3*x)) * tiltAt q α (visits L R O) π Y) +
      ∑ u : Fin (j+1), ENNReal.ofReal (excess L R D s x O π (roll π Y u.val)) := by
  rw [Quay.lift,loss,flag]
  split
  next hf =>
    rw [mul_one]
    by_cases hw : Swale.tally q (visits L R O) π Y ≤ 3*x
    · refine le_add_right (le_mul_of_one_le_right' ?_)
      rw [tiltAt,fac_mul,← fac_zero,fac_le]
      linarith only [mul_le_mul_of_nonneg_left hw hα]
    refine le_add_left ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => show
      0 ≤ excess L R D s x O π (roll π Y (u : Fin (j+1)).val) from over_nn hD _ _ _ _),
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (enough hO hR hq hD hp hx hs hf (lt_of_not_ge hw))
  rw [mul_zero];exact zero_le

lemma lift_meas {F : Perm (Fin n) → Vec Space n → ℝ≥0∞}
    (hf : ∀ π, Measurable (F π)) (π : Perm (Fin n)) (j : ℕ) :
    Measurable (Quay.lift F π (j:=j)) := by
  exact (hf π).comp (show Measurable (Harbor.head (n:=n) (j:=j)) by unfold Harbor.head;fun_prop)

lemma sampled (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hp : 0 < s) (hx : 0 < x) (hs : 1 ≤ s*x) (hα : 0 ≤ α)
    (n j : ℕ) :
    sample hv hL T n j (Quay.lift (loss L R x O q)) ≤
      fac (α*(3*x)) * sample hv hL T n j (tiltAt q α (visits L R O)) +
      (ENNReal.ofReal D * sample hv hL T n j (many L R R O 0 x) +
      fac (-(s*(D*x))) * sample hv hL T n j (Quay.lift (fun _ => Porch.tilt L R (2*s) O))) := by
  have hl (π : Perm (Fin n)) :
      Measurable (Quay.lift (fun _ => Porch.tilt L R (2*s) O) π (j:=j)) :=
    lift_meas (fun _ => Porch.tilt_meas ..) _ _
  rw [← Porch.scale,← three hv hL hT (fun π => many_meas L R R x O π j) hl
    ENNReal.ofReal_ne_top (fac_fin _)]
  refine average hv hL hT (fun π => lift_meas (fun _ => loss_meas ..) π _)
    (fun π => measurable_const.mul (Cape.tiltAt_meas (Cape.visits_meas ..) _ _ _))
    (fun π => (measurable_const.mul (many_meas ..)).add (measurable_const.mul (hl π)))
    (fun π Y => ?_)
  simpa only [weight hD] using charge hO hR hq hD hp hx hs hα π Y

end Bulk.Firth
