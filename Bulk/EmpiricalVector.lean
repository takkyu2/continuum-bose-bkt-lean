module

public import Bulk.EmpiricalSingle

/-! # Finite vectors of empirical proportions, with a common rate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

lemma zero_small : small x (fun _ _ => 0) := by
  intro ε hε
  refine ⟨1,1,one_pos,one_pos,?_⟩
  filter_upwards [legal] with p hp
  simp only [dev, if_neg hε.not_ge, mean_const hp.1 (one_pos.trans_le hp.2) one_pos]
  positivity

lemma small_add {F G : Readout} (hF : small x F) (hG : small x G) :
    small x (fun n π => F n π + G n π) := by
  intro ε hε
  obtain ⟨c,C,hc,hC,h⟩ := hF _ (half_pos hε)
  obtain ⟨d,D,hd,hD,g⟩ := hG _ (half_pos hε)
  refine ⟨min c d,C+D,lt_min hc hd,add_pos hC hD,?_⟩
  filter_upwards [legal,h,g] with p hp hf hg
  have hl := one_pos.trans_le hp.2
  have ht : ∀ a : ℝ, min c d ≤ a →
      Real.exp (-a*p.L^3) ≤ Real.exp (-min c d*p.L^3) := fun a ha =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (by positivity))
  rw [add_mul]
  refine le_trans ?_ (add_le_add
    (hf.trans (mul_le_mul_of_nonneg_left (ht _ (min_le_left _ _)) hC.le))
    (hg.trans (mul_le_mul_of_nonneg_left (ht _ (min_le_right _ _)) hD.le)))
  unfold dev
  rw [← Tag.add]
  refine Tag.mono hp.1 hl one_pos fun π => ?_
  split_ifs <;> linarith

def spectrum (x z : ℝ) (B : ℕ) : Readout :=
  fun n π => ∑ i ∈ range B, delta x z i n π

lemma vector (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (B : ℕ) : small x (spectrum x z B) := by
  induction B with
  | zero => unfold spectrum; simpa using (zero_small (x:=x))
  | succ B ih =>
    unfold spectrum
    simpa only [spectrum,sum_range_succ] using small_add ih (single hx hz h1 he B)

lemma rare {F : Readout} (hx : 0 < x) (hf : small x F) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in near x, dev p F ε ≤ Real.exp (-c*((p.n+1:ℕ):ℝ)) := by
  obtain ⟨c,C,hc,hC,ht⟩ := hf _ hε
  have hV := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (period_lim (x:=x))).const_mul_atTop
    (half_pos hc)
  refine ⟨c/(4*x),by positivity,?_⟩
  filter_upwards [legal,ht,hV.eventually (eventually_ge_atTop (Real.log C)),
    dense.eventually_le_const (by linarith : x < 2*x)] with p hp h hC' hn
  have hl := one_pos.trans_le hp.2
  have hu := (div_le_iff₀ (pow_pos hl 3)).mp hn
  have hs := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/(4*x))
  rw [show c / (4*x) * (2*x*p.L^3) = c/2*p.L^3 by field_simp; norm_num] at hs
  refine h.trans ?_
  rw [← Real.exp_log hC,← Real.exp_add,Real.exp_le_exp]
  change Real.log C ≤ c/2*p.L^3 at hC'
  linarith

end Bulk.Empirical
