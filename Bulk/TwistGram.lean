module

public import Bulk.TwistAngles
public import Bulk.TwistDrift
public import Gas.Gaussian

/-!
# Translation of all particles gives a positive definite function

We use the heat kernel at half time as Gram vectors, including the
permutation and lift sums. Finiteness is needed only almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace Bulk.Vector

open Kernel Limit BoseGas2D.Gas.Analytic

variable {V : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

theorem pos_int {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι]
    (a : ι → ℝ) (K : ι → ι → Ω → ℝ≥0∞)
    (hm : ∀ i j, Measurable (K i j)) (hf : ∀ i j, ∫⁻ x, K i j x ∂μ ≠ ⊤)
    (hp : ∀ᵐ x ∂μ, 0 ≤ ∑ i, ∑ j, a i * a j * (K i j x).toReal) :
    0 ≤ ∑ i, ∑ j, a i * a j * (∫⁻ x, K i j x ∂μ).toReal := by
  have he (i j : ι) := ae_lt_top (hm i j) (hf i j)
  have hi (i j : ι) : Integrable (fun x => a i * a j * (K i j x).toReal) μ := by
    refine Integrable.const_mul ?_ _
    refine ⟨(hm i j).ennreal_toReal.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_toReal_le)
      (lt_top_iff_ne_top.mpr (hf i j))
  have h := integral_nonneg_of_ae hp
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_const_mul, integral_toReal (hm i j).aemeasurable (he i j)]

theorem pos_sym {ι : Type} [Fintype ι] (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t)
    (a : ι → ℝ) (Y : ι → Fin n → Space)
    (hY : ∀ i j, symHeat V L t (Y i) (Y j) ≠ ⊤) :
    0 ≤ ∑ i, ∑ j, a i * a j * (symHeat V L t (Y i) (Y j)).toReal := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  let K (i j : ι) (Q : Fin n → Space) := symHeat V L s (Y i) Q * symHeat V L s (Y j) Q
  have hm (i : ι) : Measurable (symHeat V L s (Y i)) :=
    (measurable_symHeat hV hL hs).comp measurable_prodMk_left
  have hf (i j : ι) : ∫⁻ Q, K i j Q ∂cellVol L n ≠ ⊤ := by
    unfold K
    rw [← symHeat_gram hV hL hs]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hY i j)
  have h := pos_int (cellVol L n) a K (fun i j => (hm i).mul (hm j)) hf
    (.of_forall fun Q => by
      refine le_of_le_of_eq (sq_nonneg (∑ i, a i * (symHeat V L s (Y i) Q).toReal)) ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by unfold K; rw [ENNReal.toReal_mul]; ring)
  unfold K at h
  simp only [← symHeat_gram hV hL hs, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0:ℝ) < n !)
  rw [Finset.mul_sum]
  simpa only [Finset.mul_sum, mul_left_comm] using h

def translated (V : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (v : Space) : ℝ≥0∞ :=
  ∫⁻ X, symHeat V L t X (fun i => X i + v) ∂cellVol L n

theorem trans_fin (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (v : Space) :
    translated V L t n v ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ X, symHeat V L t X X ∂cellVol L n) ?_ ?_
  · rw [trace_symHeat hL ht hV]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine lintegral_mono fun X => ?_
  have h := symHeat_am hV hL ht X (fun i => X i + v)
  rw [symHeat_add hV hL ht, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

theorem trans_plane {ι : Type} [Fintype ι] (hV : IsRepulsive V) (hL : 0 < L)
    (ht : 0 < t) (n : ℕ) (a : ι → ℝ) (x : ι → Space) :
    0 ≤ ∑ i, ∑ j, a i * a j * (translated V L t n (drift (x i - x j) t)).toReal := by
  let Y (i : ι) (X : Fin n → Space) (j : Fin n) := X j - drift (x i) t
  let K (i j : ι) (X : Fin n → Space) := symHeat V L t (Y i X) (Y j X)
  have he (i j : ι) : (∫⁻ X, K i j X ∂cellVol L n) =
      translated V L t n (drift (x i - x j) t) := by
    refine lintegral_congr fun X => ?_
    unfold K
    rw [← symHeat_add hV hL ht _ _ (drift (x i) t)]
    simp only [Y, sub_add_cancel, drift, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  have hm (i j : ι) : Measurable (K i j) := by
    refine (measurable_symHeat hV hL ht).comp (f := fun X => (Y i X, Y j X)) ?_
    unfold Y
    fun_prop
  have hf (i j : ι) : ∫⁻ X, K i j X ∂cellVol L n ≠ ⊤ := by
    rw [he]; exact trans_fin hV hL ht _ _
  have hg : ∀ᵐ X ∂cellVol L n, ∀ i j, K i j X < ⊤ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_lt_top (hm i j) (hf i j)
  have h := pos_int (cellVol L n) a K hm hf (hg.mono fun X hx =>
    pos_sym hV hL ht a (fun i => Y i X) fun i j => (hx i j).ne)
  simpa only [he] using h

theorem trans_pos (hV : IsRepulsive V) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (z : Space) :
    Positive fun r => (translated V L t n (drift (r • z) t)).toReal := by
  intro ι _ a x
  simpa only [Form, add_zero, sub_smul] using trans_plane hV hL ht n a (fun i => x i • z)

end Bulk.Vector
