module

public import Bulk.SwaleGain

/-! # The admissible tilt and its total mass over a family of balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Swale
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

open Strait (Lawful Root view charge)
open Shore (dens_meas)
variable {f₀ g₀ : Leg j → ℝ} {F₀ U₀ : Obs (Leg j)} {τ σ₀ : ℝ}
    {π₀ : Perm ι} {W₀ : Finset ι}

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

def tilt (u : ℕ → ℝ) (q : ℕ) (a : ℝ) (f : Leg j → ℝ) : Obs (Leg j) :=
  fun ι _ _ π X => fac (u (Fintype.card ι) - a*tally q f π X)

lemma tilt_legal (u : ℕ → ℝ) (q : ℕ) (a : ℝ) (hf : Measurable f₀) :
    Legal (tilt u q a f₀) where
  meas π := fac_meas.comp (measurable_const.sub (measurable_const.mul (tally_meas hf q π)))
  symm := by
    intro ι κ _ _ _ _ e π Y
    rw [tilt,tilt,Fintype.card_congr e,tally_map]

lemma tilt_admissible (hf : Measurable f₀) (hf' : ∀ z, f₀ z ≤ 1) (ha : 0 ≤ a₁)
    (hu : ∀ n i : ℕ, i < q → u₀ (i+1+n) ≤ u₀ n + x)
    (hl : ∀ n : ℕ, (τ+a₁)*(l+1:ℕ) + u₀ n ≤ u₀ (l+1+n)) :
    Admissible (tilt u₀ q a₁ f₀) q l x τ where
  legal := tilt_legal _ _ _ hf
  short := by
    intro n i hi π X Z
    rw [tilt,tilt,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,fac_mul,fac_le,
      tally_join,ite_eq_left (show i+1 ≤ q by omega),zero_add]
    linarith only [hu n i hi]
  long := by
    intro n π X Z
    rw [tilt,tilt,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,fac_mul,fac_le,tally_join]
    have he : amt f₀ Z ≤ (l+1:ℕ) :=
      (sum_le_sum fun i _ => hf' (Z i)).trans_eq (by simp)
    split <;>linarith only [hl n, mul_le_mul_of_nonneg_left he ha,
      mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) (l+1))]

omit [DecidableEq ι] in
lemma tally_family (q : ℕ) (f : Fin m → Leg j → ℝ) (π : Perm ι) (X : ι → Leg j) :
    tally q (fun P => ∑ i, f i P) π X = ∑ i, tally q (f i) π X := by
  unfold tally;rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [score,sum_ite_irrel]

lemma seated_family (F : Obs (Leg j)) (q : ℕ) (hf : ∀ i z, 0 ≤ f₁ i z) :
    (fun ι _ _ π X => ∑ i, seated F q (f₁ i) ι π X : Obs (Leg j)) =
      seated F q (fun P => ∑ i, f₁ i P) := by
  funext ι _ _ π X
  simp only [seated,tally_family,← mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => tally_nn (hf i) _ _ _)]

theorem family (h : ∀ i, Gulf.Credit G q l x τ B (f₁ i)) (hB : 0 ≤ B)
    (hF : Admissible F₀ q l x τ) (hl : q < l+1)
    (hf : ∀ i, Measurable (f₁ i)) (h₀ : ∀ i z, 0 ≤ f₁ i z) (hN : l+1 ≤ N)
    (hp : ∀ Z : Paths (l+1) j, price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z))) :
    m * total G (N-(l+1)) F₀ ≤
      ENNReal.ofReal (2*B) * total G N (seated F₀ q (fun P => ∑ i, f₁ i P)) := by
  have he := sum_le_sum (s:=univ) fun i _ =>
    gain (h i) hB hF hl (hf i) (h₀ i) hN hp
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    total_sum _ _ (fun i => seated F₀ q (f₁ i)) _
      (fun i _ => seated_legal hF.legal (hf i) _),seated_family _ _ h₀] at he
  exact he

end Bulk.Swale
