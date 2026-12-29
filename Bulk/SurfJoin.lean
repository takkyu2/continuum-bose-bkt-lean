module

public import Bulk.SurfLink

/-! # Composition of the free heat kernel with a constant-orbital source -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open LoopBounds

lemma bonus_add (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bonus (t+s) = bonus t * bonus s + bonus t + bonus s := by
  have hu := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hv := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  unfold bonus
  rw [← ENNReal.ofReal_mul hu,← ENNReal.ofReal_add (mul_nonneg hu hv) hu,
    ← ENNReal.ofReal_add (by positivity) hv,Real.exp_add]
  congr 1;ring

lemma link_join (hL : 0 < L) (ht : 0 < t) (hs : 0 < s) (c u : ℝ≥0∞) (x y : Space) :
    ∫⁻ z in cell L, link L t c x z * link L s u z y =
    link L (t+s) (c*u+c+u) x y := by
  have h1 : Measurable (fun z => pheat L t (z-x)) := (measurable_pheat _ _).comp (by fun_prop)
  have h2 : Measurable (fun z => pheat L s (y-z)) := (measurable_pheat _ _).comp (by fun_prop)
  have h3 : (∫⁻ z in cell L, pheat L s (y-z)) = 1 := by
    simp_rw [pheat_sub_comm L s y]
    exact lintegral_cell_pheat hL hs _
  simp only [link,add_mul,mul_add]
  erw [lintegral_add_left ((measurable_const.add (h1.mul measurable_const))),
    lintegral_add_left measurable_const,lintegral_add_left (measurable_const.mul h2),
    lintegral_const_mul _ h2,lintegral_mul_const _ h1,lintegral_pheat_mul_pheat hL ht hs,
    lintegral_cell_pheat hL ht,h3,setLIntegral_const,Unfold.volume_cell hL]
  have hc : c*(V L)⁻¹*(u*(V L)⁻¹)*V L = c*u*(V L)⁻¹ := by
    rw [mul_assoc _ _ (V L),mul_assoc u,ENNReal.inv_mul_cancel (V_ne hL) (V_fin L)]
    ring
  change c*(V L)⁻¹*(u*(V L)⁻¹)*V L + _ + _ = _
  rw [hc]
  ring

open BoseGas2D.Gas.LoopBounds (steps step)

lemma tilted_steps (hL : 0 < L) (ht : 0 < t) (hs : 0 ≤ s) (k : ℕ) (x y : Space) :
    steps (Half.box L) (fun _ => link L t (bonus s)) k (fun z => link L t (bonus s) z y) x =
      link L (((k+1:ℕ):ℝ)*t) (bonus (((k+1:ℕ):ℝ)*s)) x y := by
  induction k generalizing x with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps,step]
    simp_rw [ih]
    rw [Half.box,link_join hL ht (by positivity),← bonus_add hs (by positivity),
      Nat.cast_succ (k+1),add_comm ((k+1:ℕ):ℝ),add_mul,add_mul,one_mul,one_mul]

end Bulk.Surf
