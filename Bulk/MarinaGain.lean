module

public import Bulk.MarinaTrim

/-! # A lower bound on total contact with eligible partners -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)} {l₀ : Fin n}
open Surfside (pivot reward Within)
open Porch (slice)

def headroom (A H : ℝ) := 2*(H+2*A+1)

lemma close (hA : 0 ≤ A) (hH : 0 < H) (ht : 0 < t) (hr : R ≤ √(2*t))
    (hp : torusNorm L (x₂-x₀) ≤ A*√(2*t)) (hz : torusNorm L (x₁-o) ≤ A*√(2*t))
    (ho : torusNorm L (o-x₀) < H*√(2*t)) :
    Within L R (headroom A H) t x₀ x₁ x₂ := by
  have h : √(2*t) ≤ 2*√t := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ H+2*A+1 by positivity)
  have h₁ := Cabin.triangle L x₁ o x₀
  have h₂ := Cabin.triangle L x₁ x₀ x₂
  rw [Choice.torusNorm_sub_comm L x₀ x₂] at h₂
  unfold Within headroom
  constructor <;> linarith [show 0 ≤ A*√(2*t) by positivity]

def score (π : Perm (Fin n)) (k : ℕ) (P : Fin n → Fin n → ℝ≥0∞) :=
  ∑ i, ∑ w, flag (Apart π k i w) * P i w

def check (ha : a+1 = 2*(j+1)) (v : Space → ℝ≥0∞) (L h : ℝ) (l k : ℕ)
    (π : Perm (Fin n)) (Y : Paths n a) := score π k
  (fun i w => expect v L h l π i (Surfside.mark ha v L l i w) Y)

lemma score_le {S : Finset (Fin n)} {τ : Fin n → Fin n} (ht : ∀ i ∈ S, Apart π k i (τ i))
    (P : Fin n → Fin n → ℝ≥0∞) : ∑ i ∈ S, P i (τ i) ≤ score π k P := by
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset (subset_univ S))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ (τ i)))
  rw [flag,ite_eq_left (ht i hi),one_mul]

lemma check_meas (ha : a+1 = 2*(j+1)) (hv : Measurable v) (L h : ℝ) (l k : ℕ)
    (π : Perm (Fin n)) : Measurable (check ha v L h l k π) := by
  unfold check score
  exact measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun w _ =>
    measurable_const.mul (expect_meas hv _ _ _ _ _ (Surfside.mark_meas ha hv _ _ i w))

def factor (v : Space → ℝ≥0∞) (C δ A H ε t : ℝ) :=
  reward v C δ (headroom A H) ε * crest t

lemma match_gain (ha : a+1 = 2*(j+1)) (fr : Frame v C R L h d b δ j) (hi : 0 < strength v)
    (he : 0 < ε) (hA : 0 ≤ A) (hH : 0 < H) (hr : R ≤ √(duration h a))
    {Y : Paths n a} (hf : Fit L (2*b) (A*√(duration h a)) (pivot ha) π Y J)
    {S : Finset (Fin n)} {τ : Fin n → Fin n}
    (hs : S ⊆ J) (hu : ∀ i ∈ S, τ i ∈ J) (ht : Set.InjOn τ ↑S)
    (hm : ∀ i ∈ S, Apart π k i (τ i) ∧ torusNorm L (Y (τ i) 0-Y i 0) < H*√(duration h a))
    (hk : 1 ≤ k) :
    let P := ENNReal.ofReal (factor v C δ A H ε (duration h j))
    P * S.card ≤ check ha v L h (Kernel.cutoff fr.good fr.box) k π Y + P * ENNReal.ofReal (ε*n) := by
  intro P
  have hb : b ≤ 2*b := by linarith [fr.radius]
  refine (Surfside.gain (π:=π) (Y:=Y) (τ:=τ) (S:=S) (H:=headroom A H) ha fr hi he
    (fun i hi w hw hn => hb.trans (hf.fst i (hs hi) w (hs hw) hn))
    (fun i hi w hw hn => hf.mid _ (hu i hi) _ (hu w hw) (fun h => hn (ht hi hw h)))
    (fun i hi w hw hn => hb.trans (hf.last i (hs hi) w (hs hw) hn))
    (fun i h => (hm i h).1.2.2.1.symm) ?_).trans ?_
  case refine_2 =>
    unfold check
    exact add_le_add (score_le (fun i h => (hm i h).1)
      (fun i w => expect v L h (Kernel.cutoff fr.good fr.box) π i
        (Surfside.mark ha v L (Kernel.cutoff fr.good fr.box) i w) Y)) le_rfl
  intro i h'
  obtain ⟨hp,hq⟩ := hm i h'
  have h₁ := (stays_at (hf.short (hs h')) (hk.trans_lt hp.1)).1
  have h₂ := (stays_at (hf.short (hu i h')) (hk.trans_lt hp.2.1)).2 (pivot ha)
  rw [Surfside.span ha] at hr h₁ h₂ hq
  exact close hA hH (duration_pos fr.step _) hr h₁ h₂ hq

end Bulk.Marina
