module

public import Bulk.HalfMarked
public import Bulk.HalfPhysical

/-! # Trace of the ordered kernel with one distinguished free particle -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard LoopBounds Kernel
variable {v : Space → ℝ≥0∞} {L t r : ℝ} {n : ℕ}

def diagTerm (v : Space → ℝ≥0∞) (L t r : ℝ) (p : Fin (n+1)) (X : Fin (n+1) → Space) :=
  pheat L (r*t) (X p - X 0) * symHeat v L t (drop X) (drop X)

def offTerm (v : Space → ℝ≥0∞) (L t r : ℝ) (p : Fin (n+1)) (X : Fin (n+1) → Space) :=
  pheat L (r*t) (X p - X 0) * symHeat v L t (drop X) (drop (X ∘ swap 0 p))

lemma split_marked (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (X : Fin (n+1) → Space) :
    plain (wide hv hL ht r n) X = ∑ p, offTerm v L t r p X := by
  rw [plain,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [offTerm,← heat_bose hv hL ht,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [line,wide_val]
  have he : drop (X ∘ Perm.decomposeFin.symm (p,π)) = drop (X ∘ swap 0 p) ∘ π := by
    funext i
    simp [drop]
  rw [he,Function.comp_apply,Perm.decomposeFin_symm_apply_zero]

lemma off_le (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (p : Fin (n+1)) (X : Fin (n+1) → Space) :
    2 * offTerm v L t r p X ≤ diagTerm v L t r p X + diagTerm v L t r p (X ∘ swap 0 p) := by
  unfold offTerm diagTerm
  rw [Function.comp_apply,Function.comp_apply,swap_apply_right,swap_apply_left,pheat_sub_comm _ _ (X 0),
    ← mul_add,mul_left_comm]
  exact mul_le_mul_right (symHeat_am hv hL ht _ _) _

lemma int_off (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (p : Fin (n+1)) :
    (∫⁻ X, offTerm v L t r p X ∂confM (box L) (n+1)) ≤
      ∫⁻ X, diagTerm v L t r p X ∂confM (box L) (n+1) := by
  have hm : Measurable (diagTerm v L t r p) :=
    ((measurable_pheat _ _).comp ((measurable_pi_apply p).sub (measurable_pi_apply 0))).mul
      ((measurable_symHeat hv hL ht).comp (measurable_drop.prodMk measurable_drop))
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,two_mul]
  refine (lintegral_mono (off_le hv hL ht r p)).trans (le_of_eq ?_)
  rw [lintegral_add_left hm,lintegral_relabel]

lemma int_diag_zero (hL : 0 < L) (hv : IsRepulsive v) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    (∫⁻ X, diagTerm v L t r 0 X ∂confM (box L) (n+1)) =
      (ENNReal.ofReal (L^3) * pheat L (r*t) 0) *
       ∫⁻ Y, symHeat v L t Y Y ∂confM (box L) n := by
  have h := int_split (n:=n) (box L) (f:=fun _ => pheat L (r*t) 0)
    (g:=fun Y => symHeat v L t Y Y) measurable_const
    ((measurable_symHeat hv hL ht).comp (measurable_id.prodMk measurable_id))
  rw [lintegral_const,box,Measure.restrict_apply_univ,Unfold.volume_cell hL,mul_comm (pheat _ _ _)] at h
  simpa only [diagTerm,sub_self] using h

lemma int_diag_succ (hL : 0 < L) (hv : IsRepulsive v) (ht : 0 < t) (hr : 0 < r)
    (i : Fin n) :
    (∫⁻ X, diagTerm v L t r i.succ X ∂confM (box L) (n+1)) =
       ∫⁻ Y, symHeat v L t Y Y ∂confM (box L) n := by
  have hm : Measurable (diagTerm v L t r i.succ) :=
    ((measurable_pheat _ _).comp ((measurable_pi_apply i.succ).sub (measurable_pi_apply 0))).mul
      ((measurable_symHeat hv hL ht).comp (measurable_drop.prodMk measurable_drop))
  unfold confM
  rw [Unfold.lintegral_pi_cons _ hm]
  simp only [diagTerm,drop,Function.comp_def,Fin.cons_zero,Fin.cons_succ]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun Y => ?_
    simp_rw [pheat_sub_comm L (r*t) (Y i)]
    rw [lintegral_mul_const _ (by fun_prop),box,lintegral_cell_pheat hL (by positivity),one_mul]
  exact ((show Measurable fun p : Space × (Fin n → Space) => pheat L (r*t) (p.2 i - p.1)
    by fun_prop).mul ((measurable_symHeat hv hL ht).comp (measurable_snd.prodMk measurable_snd))).aemeasurable

lemma wide_unnorm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    (∫⁻ X, plain (wide hv hL ht r n) X ∂confM (box L) (n+1)) ≤
      (n + ENNReal.ofReal (L^3) * pheat L (r*t) 0) *
      ∫⁻ Y, plain (heat hv hL ht n) Y ∂confM (box L) n := by
  have hm (p : Fin (n+1)) : Measurable (offTerm v L t r p) :=
    ((measurable_pheat _ _).comp ((measurable_pi_apply p).sub (measurable_pi_apply 0))).mul
      ((measurable_symHeat hv hL ht).comp (measurable_drop.prodMk
        (measurable_drop.comp (measurable_relabel _ measurable_id))))
  have he (Y : Fin n → Space) : plain (heat hv hL ht n) Y = symHeat v L t Y Y :=
    heat_bose hv hL ht Y Y
  simp_rw [split_marked,he]
  rw [lintegral_finsetSum _ fun p _ => hm p]
  refine (sum_le_sum fun p _ => int_off hv hL ht r p).trans_eq ?_
  rw [Fin.sum_univ_succ,int_diag_zero hL hv ht]
  simp_rw [int_diag_succ hL hv ht hr]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,add_comm]

lemma wide_tr (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    ((n+1:ℕ):ℝ≥0∞) * tr (wide hv hL ht r n) ≤
      (n + ENNReal.ofReal (L^3) * pheat L (r*t) 0) * tr (heat hv hL ht n) := by
  have hc : ((n+1:ℕ):ℝ≥0∞) ≠ 0 := by simp
  rw [← plain_tr,← plain_tr,← mul_assoc,Nat.factorial_succ,Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl (ENNReal.natCast_ne_top _)),← mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _),one_mul,mul_left_comm _ ((n ! : ℝ≥0∞)⁻¹)]
  exact mul_le_mul_right (wide_unnorm hv hL ht hr n) _

end Bulk.Half
