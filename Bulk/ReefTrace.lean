module

public import Bulk.ReefOutgoing

/-! # Closing costs one free heat kernel and the lower particle number partition function -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

lemma diag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (∫⁻ P, symHeat v L (1/T) P P ∂Measure.pi fun _ : Fin n => box L) =
      (n ! : ℝ≥0∞) * Z v L T n := by
  have he := trace_symHeat hL (one_div_pos.mpr hT) hv n
  rw [Z,partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re]
  rw [cellVol,Unfold.restrict_cell_pi] at he
  exact he

lemma stop_branch (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (b : ℝ≥0∞) :
    (n ! : ℝ≥0∞)⁻¹ *
      (∫⁻ P, b * symHeat v L (1/T) P P ∂Measure.pi fun _ : Fin n => box L) = b * Z v L T n := by
  have hm : Measurable fun P : Vec Space n => symHeat v L (1/T) P P :=
    (measurable_symHeat hv hL (one_div_pos.mpr hT)).comp (measurable_id.prodMk measurable_id)
  have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [lintegral_const_mul _ hm,diag hv hL hT,mul_left_comm,← mul_assoc ((n ! : ℝ≥0∞)⁻¹),
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_mul]

theorem source_step (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n k : ℕ) (p q : Space) :
    source hv hL (one_div_pos.mpr hT) (n+1) (k+1) p q ≤
      2 * hop L (1/T) p q * Z v L T (n+1) +
      ∫⁻ z in cell L, hop L (1/T) p z * source hv hL (one_div_pos.mpr hT) n k z q := by
  have ht := one_div_pos.mpr hT
  have hm : Measurable fun P : Vec Space (n+1) => 2 * hop L (1/T) p q * symHeat v L (1/T) P P :=
    ((measurable_symHeat hv hL ht).comp (measurable_id.prodMk measurable_id)).const_mul _
  rw [← out_sum,← stop_branch hv hL hT,← mul_add,← lintegral_add_left hm]
  exact mul_le_mul_right (lintegral_mono fun P => next_bound hv hL ht k P p q) _

end Bulk.Reef
