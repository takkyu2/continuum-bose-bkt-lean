module

public import Bulk.MarinaAverage

/-! # A positive surplus of labels above the chosen cycle cutoff -/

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

lemma short_total (π : Perm (Fin n)) (P : Vec Space n) (k : ℕ) :
    Shore.total k (fun _ => 1) π P = ((short π k).card:ℝ) := by
  unfold Shore.total Shore.score short
  rw [← sum_filter];simp

lemma cutoff (_he : 0 < ε) (hx : x+34*(ε*n) ≤ n)
    (π : Perm (Fin n)) (Y : Paths n j) :
    (34:ℝ≥0∞)*ENNReal.ofReal (ε*n) ≤ headCount k π Y +
      (34*ENNReal.ofReal (ε*n))*Quay.lift (Tide.short k (fun _ => 1) x) π Y := by
  rw [Quay.lift,Tide.short,short_total]
  split
  · rw [mul_one];exact le_add_left le_rfl
  next h =>
    rw [mul_zero,add_zero,headCount,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_ofNat (n:=34),← ENNReal.ofReal_mul (by norm_num)]
    have hc : ((short π k).card:ℝ) + (active π k).card = n := by
      exact_mod_cast ((short π k).card_add_card_compl.trans (Fintype.card_fin n))
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma excess (G : Model (Leg j)) (he : 0 < ε) (hx : x+34*(ε*n) ≤ n)
    (hz : Z G n ≠ ∞)
    (ht : part G n (Quay.lift (Tide.short k (fun _ => 1) x)) ≤ ENNReal.ofReal (1/2) * Z G n) :
    Supply G ε k n := by
  let F := Quay.lift (n:=n) (j:=j) (Tide.short k (fun _ => 1) x)
  let M := ENNReal.ofReal (ε*n)
  have hm : (34:ℝ≥0∞)*M ≠ ∞ := by unfold M;finiteness
  have h : 34*M*Z G n ≤ part G n (headCount k) + 34*M*part G n F := by
    rw [← Breakers.constant G n hm,part_mul G n F hm,
      ← part_add G n (headCount k) _ (fun _ => measurable_const)]
    exact part_mono G (cutoff he hx)
  have heq : (34:ℝ≥0∞)*M*(ENNReal.ofReal (1/2)*Z G n) = 17*M*Z G n := by
    have h₁ : (34:ℝ≥0∞)*ENNReal.ofReal (1/2) = 17 := by
      rw [← ENNReal.ofReal_ofNat (n:=34),← ENNReal.ofReal_mul (by norm_num),
        show (34:ℝ)*(1/2) = 17 by norm_num,ENNReal.ofReal_ofNat]
    rw [← h₁];ring
  have h₀ := h.trans (add_le_add le_rfl (mul_le_mul_right ht _))
  rw [heq,show (34:ℝ≥0∞)*M*Z G n = 17*M*Z G n + 17*M*Z G n by ring] at h₀
  exact (ENNReal.add_le_add_iff_right (show (17:ℝ≥0∞)*M*Z G n ≠ ∞ by unfold M;finiteness)).mp h₀

lemma finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∀ᶠ j in atTop, Z (mesh hv hL hT j) n ≠ ∞ := by
  have hf : Surf.Z v L T n < ∞ := ENNReal.ofReal_lt_top
  exact ((unit hv hL hT n).eventually (gt_mem_nhds hf)).mono fun _ hj => (ne_of_lt hj)

lemma supply (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (he : 0 < ε)
    (hx : x+34*(ε*n) ≤ n)
    (h : Shore.num v L T k (fun _ => 1) n x / Shore.den v L T n ≤ 1/4) :
    ∀ᶠ j in atTop, Supply (mesh hv hL hT j) ε k n := by
  have hp : 0 < Shore.den v L T n := Tag.partition_pos hv hL hT n
  have he' : Tide.trace hv hL hT (n:=n) (Tide.short k (fun _ => 1) x) ≤
      ENNReal.ofReal (1/4) * Surf.Z v L T n := by
    rw [Tide.short_total hv hL hT measurable_const,Surf.Z,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp h)
  have hu := Sandflat.obs hv hL hT (Tide.short_meas measurable_const k x)
    (U:=1) (fun _ _ => by unfold Tide.short;split <;>simp) (by simp) (by norm_num) he'
  rw [show (2:ℝ)*(1/4) = 1/2 by norm_num] at hu
  filter_upwards [finite hv hL hT n,hu] with j hj hj'
  exact excess _ he hx hj hj'

end Bulk.Marina
