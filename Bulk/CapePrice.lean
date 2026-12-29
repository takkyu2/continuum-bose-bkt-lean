module

public import Bulk.CapeEstimate

/-! # Choice of slopes from adjacent physical partition functions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cape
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

open Swale (tilt suffix plain tally)
open Narrows (Interior slope)
open Channel (Scale dilute twice)
variable {P : Scale ρ} {X₀ Y₁ : ℕ → ℝ≥0∞} {h₀ γ₀ : ℝ}

def price (X Y : ℝ) (N : ℕ) := Basin.price X (Y/8) N

lemma sides (h : b₁ ≤ x) (i N : ℕ) :
    (i ≤ N → price x b₁ N i = x*(i-(N:ℝ))) ∧
    (N ≤ i → price x b₁ N i = b₁*(i-(N:ℝ))) := by
  have hx : 8*(b₁/8) ≤ x := by linarith
  exact ⟨Basin.before hx,fun hi => (Basin.after hx hi).trans (by ring)⟩

lemma gains (h : b₁ ≤ x) (i n N : ℕ) :
    b₁*(i+1:ℕ) + price x b₁ N n ≤ price x b₁ N (i+1+n) ∧
    price x b₁ N (i+1+n) ≤ price x b₁ N n + x*(i+1:ℕ) := by
  have he := Basin.slopes (show 8*(b₁/8) ≤ x by linarith)
    (show n ≤ i+1+n by omega) N
  unfold price
  rw [Nat.cast_add,add_sub_cancel_right,show 8*(b₁/8) = b₁ by ring] at he
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

lemma ratio (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    fac (slope v L T n) * Surf.Z v L T (n+1) = Surf.Z v L T n := by
  have h (i : ℕ) : 0 < Shore.den v L T i := Tag.partition_pos hv hL hT _
  change fac (Real.log (Shore.den v L T n / Shore.den v L T (n+1))) *
    ENNReal.ofReal (Shore.den v L T (n+1)) = ENNReal.ofReal (Shore.den v L T n)
  rw [fac,Real.exp_log (div_pos (h _) (h _)),← ENNReal.ofReal_mul (div_pos (h _) (h _)).le,
    div_mul_cancel₀ _ (h _).ne']

def weighted (X Y : ℝ) (N : ℕ) (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :=
  fac (price X Y N n) * Surf.Z v L T n

lemma center (X Y : ℝ) (N : ℕ) (v : Space → ℝ≥0∞) (L T : ℝ) :
    weighted X Y N v L T N = Surf.Z v L T N  := by simp [weighted,price,Basin.price]

lemma slopes (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ha : 0 < a₁) (ha' : a₁ ≤ 1) (h : b₁ ≤ x) (hn : N ≤ n)
    (hleft : ∀ i < N, slope v L T i ≤ x-a₁)
    (hright : ∀ i, N ≤ i → i < n → b₁+a₁ ≤ slope v L T i) :
    Peak (weighted x b₁ N v L T) a₁ N n := by
  refine ⟨ha,ha',hn,?_,?_⟩
  · intro i hi
    rw [weighted,weighted,← ratio hv hL hT i,← mul_assoc,← mul_assoc,fac_mul,fac_mul,
      (sides h i N).1 hi.le,(sides h (i+1) N).1 hi]
    refine mul_le_mul_left (fac_le.mpr ?_) _
    push_cast;linarith only [hleft i hi]
  intro i hi hi'
  rw [weighted,weighted,← ratio hv hL hT i,← mul_assoc,← mul_assoc,fac_mul,fac_mul,
    (sides h i N).2 hi,(sides h (i+1) N).2 (by omega)]
  refine mul_le_mul_left (fac_le.mpr ?_) _
  push_cast;linarith only [hright i hi hi']

lemma mesh_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i ≤ n, part (mesh hv hL hT (twice j)) i (fun _ _ => 1) ≤
      2*Surf.Z v L T i := by
  have ht : ∀ᶠ j : ℕ in atTop, ∀ i, 0 ≤ i → i ≤ n →
      part (mesh hv hL hT j) i (fun _ _ => 1) ≤ 2*Surf.Z v L T i :=
    Narrows.finite (fun i _ _ => (Narrows.z_close hv hL hT i).mono fun _ he => he.2)
  exact (Channel.fine.eventually ht).mono fun _ hj i hi => hj i (Nat.zero_le _) hi

end Bulk.Cape
