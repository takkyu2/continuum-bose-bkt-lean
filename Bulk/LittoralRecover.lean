module

public import Bulk.LittoralExchange

/-! # Restoring the entire exponential from marked cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
variable {G : Model S} {F U : Obs S} {w f : S → ℝ}


open Filter Topology

def term (x : ℝ) (r : ℕ) := ENNReal.ofReal (x^r / r !)

lemma term_step (hx : 0 ≤ x) (r : ℕ) :
    ((r+1:ℕ):ℝ≥0∞) * term x (r+1) = ENNReal.ofReal x * term x r := by
  rw [term,term,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hx,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  congr 1
  field_simp

@[simp] lemma term_zero (x : ℝ) : term x 0 = 1 := by simp [term]

lemma term_sum (hx : 0 ≤ x) (N : ℕ) :
    (∑ r ∈ range N, term x r) ≤ fac x := by
  unfold fac term
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.sum_le_exp_of_nonneg hx N)

lemma cutoff (C : ℝ) : ∃ p : ℕ, 1 ≤ p ∧ ∀ x : ℝ, 0 ≤ x → x ≤ C →
    fac x ≤ 2 * ∑ r ∈ range p, term x r := by
  have conv (y : ℝ) : Tendsto (fun n : ℕ => ∑ i ∈ range n, y^i / (i ! : ℝ)) atTop
      (𝓝 (Real.exp y)) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial y).hasSum.tendsto_sum_nat
  obtain ⟨p,hp,he⟩ := ((eventually_ge_atTop 1).and
    ((conv C).eventually (le_mem_nhds (show Real.exp C - 1/2 < Real.exp C by linarith)))).exists
  change Real.exp C - 1/2 ≤ ∑ i ∈ range p, C^i / (i ! : ℝ) at he
  refine ⟨p,hp,?_⟩
  intro x hx hc
  have hd : Real.exp x - ∑ i ∈ range p, x^i / (i ! : ℝ) ≤
      Real.exp C - ∑ i ∈ range p, C^i / (i ! : ℝ) := by
    refine le_of_tendsto_of_tendsto ((conv x).sub_const _) ((conv C).sub_const _) ?_
    filter_upwards [eventually_ge_atTop p] with n hn
    rw [← sum_range_add_sum_Ico (fun i => x^i / (i ! : ℝ)) hn,
      ← sum_range_add_sum_Ico (fun i => C^i / (i ! : ℝ)) hn,add_sub_cancel_left,add_sub_cancel_left]
    gcongr
  unfold term fac
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_le_exp hx])

lemma refund_bound (G : Model S) (hg : Measurable g) (hg' : ∀ z, 0 ≤ g z)
    (hF : Legal F) (q N : ℕ) (hb : price G q g 0 ≤ ENNReal.ofReal b)
    (h : ∀ n ≤ N, ∀ i < q, n+i < N → ∀ (π : Perm (Fin n)) X Z,
      refund F g 0 i π X Z ≤ fac x * F _ π X) (hB : 0 ≤ b) :
    total G N (raised q g F) ≤ fac (b * Real.exp x) * total G N F := by
  let U : Obs S := fun ι _ _ π X => fac x * F ι π X
  have hU : Legal U := ⟨fun π => measurable_const.mul (hF.meas π),
    fun e π Y => by simp only [U,hF.symm e π Y]⟩
  have hγ : 0 ≤ b * Real.exp x := by positivity
  have aux (r : ℕ) :
      total G N (tier q g r F) ≤ term (b * Real.exp x) r * total G N F := by
    induction r with
    | zero => rw [tier_zero,term_zero,one_mul]
    | succ r ih =>
      apply (ENNReal.mul_le_mul_iff_right (a:=((r+1:ℕ):ℝ≥0∞)) (by simp) (by simp)).mp
      rw [← mul_assoc,term_step hγ, mul_assoc]
      refine (upper G hg (measurable_const (a:=(0:ℝ))) hF hU h r).trans ?_
      refine le_trans ?_ (mul_le_mul_right ih _)
      rw [total_mul _ _ _ ENNReal.ofReal_ne_top]
      refine total_mono (fun n _ π X => ?_)
      have hh : price G q g (0 + field G X) ≤ ENNReal.ofReal b := by
        refine le_trans ?_ hb
        refine sum_le_sum fun i _ => lintegral_mono fun Z => mul_le_mul_right ?_ _
        rw [fac_le]
        simp only [amt,Pi.zero_apply,zero_add,sum_const_zero,neg_zero,neg_nonpos]
        exact sum_nonneg fun _ _ => field_nn G X _
      unfold pay tier U
      rw [ENNReal.ofReal_mul hB]
      exact (mul_le_mul_left hh _).trans_eq (by unfold fac;ring)
  rw [← recover G hg hg' hF]
  exact (sum_le_sum (fun r _ => aux r)).trans
    (by rw [← sum_mul]; exact mul_le_mul_left (term_sum hγ _) _)

end Bulk.Littoral
