module

public import Bulk.InwardShare

/-! # Synchronized pair averages with separated starts and separated ends -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

lemma ticket_bound (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β)
    (hL : 2*√(1+n*β) < L) (hd : 0 < b) {x' y' : Space}
    (hx : b ≤ torusNorm L (x'-x)) (hy : b ≤ torusNorm L (y'-y)) (i v : Fin n) :
    hop L (age β u i+(age β u v+1))
      (source β u i x y) (source β u v x' y') ≤ ENNReal.ofReal (ticket β u b i v) := by
  have hl (i : Fin n) : 2*√(1+age β u i) < L :=
    lt_of_le_of_lt (by gcongr;exact age_le hb hu i) hL
  have hn := age_nn (n:=n) hb hu hu'
  by_cases he : i = v
  · subst v
    have hf : b ≤ torusNorm L (source β u i x' y' - source β u i x y) := by
      unfold source;split <;>assumption
    refine (far (hn i) (hl i) hd hf).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [ticket,if_pos rfl]
    exact le_add_of_nonneg_left (add_nonneg (share_nn hb hu hu' i i) (share_nn hb hu hu' i i))
  rw [ticket,if_neg he,add_zero]
  rcases le_total (age β u v) (age β u i) with h|h
  · refine (hop_peak (u:=age β u i+(age β u v+1)) (hl i) (hn i) (by linarith [hn v]) _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (le_add_of_nonneg_right (share_nn hb hu hu' v i))
    exact by rw [share,if_pos (show v ∈ prior β u i from mem_filter.mpr ⟨mem_univ _,he,h⟩)]
  refine (hop_peak (u:=age β u i+(age β u v+1)) (hl v) (hn v) (by linarith [hn i]) _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (le_add_of_nonneg_left (share_nn hb hu hu' i v))
  exact by rw [share,if_pos (show i ∈ prior β u v from mem_filter.mpr ⟨mem_univ _,Ne.symm he,h⟩)]

end Bulk.Inward
