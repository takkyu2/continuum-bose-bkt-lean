module

public import Bulk.NarrowsBase

/-! # Upper cost of the restored charge under a small budget hypothesis -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Narrows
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


open Inward (duration phase duration_pos Guard)
open Inshore (mesh gas mesh_time)
open Breakers (Z)
open Lagoon (turns)
open Marina (Band)
open Classical
variable {γ ξ χ ζ ω₀ d₀ : ℝ}

open AddOne (step)
open Shore (den)
open Channel (Scale dilute twice fine)
open Strait (left right charge paid)
variable {P W γ₀ σ χ₀ ξ₀ y w₀ : ℝ} {G : Model (Leg j)} {S : ℝ≥0∞} {t₀ : Scale M}

lemma wide_paid (hs : S ≤ target P x k) (hn : n ≤ 2*N)
    (hz : U ≤ V)
    (h : part G n (Fairway.charge G (paid G q k)) ≤
      2*S*((n-k:ℕ):ℝ≥0∞)*U + base P x k N V) :
    part G n (Fairway.charge G (paid G q k)) ≤ 5*base P x k N V := by
  have hn' : ((n-k:ℕ):ℝ≥0∞) ≤ 2*N := by exact_mod_cast (show n-k ≤ 2*N by omega)
  refine h.trans (le_trans (add_le_add
    (mul_le_mul' (mul_le_mul' (mul_le_mul_right hs _) hn') hz) le_rfl) (le_of_eq ?_))
  unfold base;ring

lemma high_cost (h₀ : ENNReal.ofReal H*k*part G n (fun _ => Breakers.total G q) ≤
      4*base P x k N V)
    (h₁ : part G n (Fairway.charge G (paid G q k)) ≤ 5*base P x k N V) :
    part G n (charge (right G q k H) _) ≤ ENNReal.ofReal factor*base P x k N V := by
  refine (Strait.part_right G q k n H).trans
    ((add_le_add h₀ (mul_le_mul_right h₁ _)).trans_eq ?_)
  rw [factor,ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,fac]
  ring

lemma z_close (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∀ᶠ j in atTop, let G := mesh hv hL hT j
      ENNReal.ofReal (1/2)*Surf.Z v L T n ≤ Z G n ∧ Z G n ≤ 2*Surf.Z v L T n := by
  have h : Surf.Z v L T n < 2*Surf.Z v L T n := by
    have hp : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
    exact (one_mul _).symm.trans_lt
      ((ENNReal.mul_lt_mul_iff_left hp.ne' ENNReal.ofReal_ne_top).mpr (by norm_num))
  filter_upwards [Fairway.strict hv hL hT n (by norm_num : (1:ℝ)/2 < 1) one_pos,
    (Inshore.unit hv hL hT n).eventually (gt_mem_nhds h)] with j hj hu
  rw [ENNReal.ofReal_one,one_mul] at hj
  exact ⟨hj,le_of_lt hu⟩

lemma base_pos (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hP : 0 < P) (hN : 0 < N) (x : ℝ) (k : ℕ) :
    0 < base P x k N (Surf.Z v L T N) :=
  ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (by positivity)).ne' (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT N)).ne'

lemma base_fin (hV : V ≠ ∞) (P x : ℝ) (k N : ℕ) : base P x k N V ≠ ∞ := by
  unfold base target;finiteness

end Bulk.Narrows
