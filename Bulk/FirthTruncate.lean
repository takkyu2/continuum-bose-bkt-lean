module

public import Bulk.FirthVisits

/-! # Truncating the mobile count without a union bound errorWeight phases -/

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

open Wire (mark mark_true mark_nn)


def errorWeight (D p x z r : ℝ) := D * mark (x ≤ z) + Real.exp (-(p*(D*x)) + (2*p)*r)

lemma over_nn (hD : 0 ≤ D) (p x z r : ℝ) : 0 ≤ errorWeight D p x z r :=
  add_nonneg (mul_nonneg hD (mark_nn _)) (Real.exp_pos _).le

lemma truncate (hD : 0 ≤ D) (hp : 0 < s) (hx : 0 < x) (hs : 1 ≤ s*x)
    (ht : 0 ≤ t) (ht' : t ≤ b) : t ≤ x + x*errorWeight D s x t b := by
  by_cases h : x ≤ t
  · rw [errorWeight,mark_true h,mul_one]
    by_cases h' : t ≤ D*x
    · linarith [mul_pos hx (Real.exp_pos (-(s*(D*x)) + (2*s)*b))]
    have he : s*t ≤ -(s*(D*x)) + (2*s)*b := by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h') hp.le,
        mul_le_mul_of_nonneg_left ht' hp.le]
    have hh := (Real.add_one_le_exp (s*t)).trans (Real.exp_le_exp.mpr he)
    linarith only [hx,mul_le_mul_of_nonneg_left hh hx.le,mul_le_mul_of_nonneg_left hs ht,
      mul_nonneg hx.le hD]
  exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hx.le (over_nn hD _ _ _ _)))

def excess (L R D p x : ℝ) (O : Fin m → Space) (π : Perm (Fin n)) (Y : Paths n j) :=
  errorWeight D p x (mobile L R R O 0 π Y).card (population L R O (Harbor.head Y))

lemma weight (hD : 0 ≤ D) (L R p x : ℝ) (O : Fin m → Space) (π : Perm (Fin n)) (Y : Paths n j) :
    ENNReal.ofReal (excess L R D p x O π Y) =
      ENNReal.ofReal D * many L R R O 0 x π Y +
      fac (-(p*(D*x))) * Quay.lift (fun _ => Porch.tilt L R (2*p) O) π Y := by
  unfold excess errorWeight
  rw [ENNReal.ofReal_add (mul_nonneg hD (mark_nn _)) (Real.exp_pos _).le,
    ENNReal.ofReal_mul hD,Deck.flag_eq,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

def loss (L R x : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :=
  flag (initial L R O q π P < x)

lemma loss_meas (L R x : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) :
    Measurable (loss L R x O q π) :=
  Measurable.ite (measurableSet_lt (initial_meas ..) measurable_const)
    measurable_const measurable_const

lemma loss_le (L R x : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :
    loss L R x O q π P ≤ 1 := by unfold loss flag;split <;>simp

lemma enough (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hp : 0 < s) (hx : 0 < x) (hs : 1 ≤ s*x)
    (hf : initial L R O q π (Harbor.head Y) < x)
    (hw : 3*x < Swale.tally q (visits L R O) π Y) :
    ((j+1:ℕ):ℝ) ≤ ∑ u : Fin (j+1), excess L R D s x O π (roll π Y u.val) := by
  have h (u : Fin (j+1)) : ∑ i, here L R O q π Y u i ≤
      2*x + x*excess L R D s x O π (roll π Y u.val) := by
    have ht := truncate hD hp hx hs (Nat.cast_nonneg _)
      (mobile_le hO hR π (roll π Y u.val))
    unfold excess
    linarith only [phase hO hR hq π Y u,ht,hf]
  have he := sum_le_sum (s:=univ) fun u _ => h u
  rw [← here_sum,sum_add_distrib,← mul_sum univ _ x,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith only [he,mul_le_mul_of_nonneg_right hw.le (Nat.cast_nonneg (j+1))]

end Bulk.Firth
