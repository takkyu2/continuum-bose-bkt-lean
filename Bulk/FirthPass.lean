module

public import Bulk.FirthTests

/-! # Removing the time grid on the canonical loss event -/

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


lemma pass (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hp : 0 < s) (hx : 0 < x) (hs : 1 ≤ s*x) (hα : 0 ≤ α)
    (hu : ∀ᶠ j : ℕ in atTop, sample hv hL T n (twice j) (tiltAt q α (visits L R O)) ≤ U)
    (hv' : ∀ᶠ j : ℕ in atTop, sample hv hL T n j (many L R R O 0 x) ≤ V) :
    Tide.trace hv hL hT (loss (n:=n) L R x O q) ≤
      fac (α*(3*x))*U + (ENNReal.ofReal D*V +
      fac (-(s*(D*x))) * Current.laplace v L T (2*s) (Cane.field L R O) n) := by
  have h₁ := (Quay.physical hv hL hT (F:=loss (n:=n) L R x O q)
    (fun _ => loss_meas ..) (fun π P => loss_le L R x O q π P)).comp Channel.fine
  have h₂ := ENNReal.Tendsto.const_mul
    ((Porch.laplace_lim hv hL hT hO hR (show 0 ≤ 2*s by positivity) n).comp Channel.fine)
      (Or.inr (fac_fin (-(s*(D*x)))))
  refine le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.add (tendsto_const_nhds.add h₂)) ?_
  filter_upwards [hu,Channel.fine.eventually hv'] with j hj hj'
  exact (sampled hv hL hT hO hR hq hD hp hx hs hα n (twice j)).trans
    (add_le_add (mul_le_mul_right hj _) (add_le_add (mul_le_mul_right hj' _) le_rfl))

lemma combine {y₁ : ℝ} (hU : U ≤ fac x*V + (ENNReal.ofReal D*(7*(fac y₁*V)) + fac s*(fac t*V)))
    (hx : x ≤ b) (hy : y₁ ≤ b) (hs : s+t ≤ b) :
    U ≤ (2+7*ENNReal.ofReal D)*(fac b*V) := by
  rw [← mul_assoc (fac s),fac_mul] at hU
  refine hU.trans ?_
  have hh (x : ℝ) (h : x ≤ b) := mul_le_mul_left (fac_le.mpr h) V
  exact (add_le_add (hh _ hx) (add_le_add (mul_le_mul_right (mul_le_mul_right
    (hh _ hy) _) _) (hh _ hs))).trans_eq (by ring)

lemma units (hd : 0 < d) (A T : ℝ) (m : ℕ) :
    (d*I/T)*(D*(x*(m/√d))) = (I*D*x)*size m d T ∧
    2*(d*I/T)*(C*(m*(d*(A/√d)^3))) = 2*I*C*A^3*size m d T := by
  unfold size
  refine ⟨by ring,?_⟩
  rw [div_pow,pow_succ (√d),Real.sq_sqrt hd.le]
  ring_nf
  field_simp

end Bulk.Firth
