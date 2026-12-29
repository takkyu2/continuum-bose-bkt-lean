module

public import Bulk.CycleMark
import BoseGas2D.Gas.LoopGasSplit

/-! # Two observations on a free closed walk -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.LoopBounds
namespace Bulk
open Bulk.LoopBounds
variable {v : Space → ℝ≥0∞}

lemma steps_test {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (n : ℕ) {F : Space → ℝ≥0∞} (hf : Measurable F) (x : Space) :
    steps (volume.restrict (cell L)) (fun _ => hop L h) n
      (step (volume.restrict (cell L)) (hop L h) F) x =
    ∫⁻ y in cell L, hop L (n*h+h) x y * F y := by
  induction n generalizing x with
  | zero => simp [step, steps]
  | succ n ih =>
    simp only [steps, step] at ih ⊢
    simp_rw [ih]
    have hp : 0 < (n : ℝ) * h + h := by positivity
    have e (z : Space) : hop L h x z * (∫⁻ y in cell L, hop L (n*h+h) z y * F y) =
        ∫⁻ y in cell L, hop L h x z * (hop L (n*h+h) z y * F y) :=
      (lintegral_const_mul _ (by fun_prop)).symm
    simp_rw [e]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => ?_
      simp_rw [← mul_assoc]
      rw [lintegral_mul_const _ (by fun_prop), lintegral_hop_mul_hop hL hh hp]
      push_cast
      rw [show h + (n * h + h) = (n+1:ℝ)*h + h by ring]
    · exact (show Measurable fun p : Space × Space =>
          hop L h x p.1 * (hop L (n*h+h) p.1 p.2 * F p.2) by fun_prop).aemeasurable

/-- Observations separated by m+1 edges. Both complementary arcs retain
their full time length. -/
theorem bridge_mark {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {n m : ℕ} (hm : m < n) (F : Space → Space → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    ∫⁻ w, links (hop L h) (finRotate (n+1)) w * F (w 0) (w ⟨m+1, by omega⟩)
        ∂(Measure.pi fun _ => volume.restrict (cell L)) =
    ∫⁻ x in cell L, ∫⁻ y in cell L, hop L (m*h+h) x y *
      (F x y * hop L (((n-(m+1) : ℕ) : ℝ)*h+h) y x) := by
  let ν := volume.restrict (cell L)
  let M (x : Space) (i : ℕ) (y z : Space) :=
    hop L h y z * (if i = m then F x z else 1)
  have hM : ∀ i, Measurable fun p : Space × Space × Space => M p.1 i p.2.1 p.2.2 := by
    intro i
    refine (measurable_hop _ _ (by fun_prop) (by fun_prop)).mul ?_
    by_cases hi : i = m
    · simp only [ite_eq_left hi]
      exact hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · simp only [ite_eq_right hi]
      exact measurable_const
  calc
    _ = ∫⁻ w : Fin (n+1) → Space, 1 * ∏ i : Fin (n+1),
        M (w 0) i (w i) (w (finRotate (n+1) i)) ∂(Measure.pi fun _ => ν) := by
      refine lintegral_congr fun w => ?_
      simp only [M,one_mul,Finset.prod_mul_distrib,links]
      congr 1
      rw [Finset.prod_eq_single_of_mem (⟨m,by omega⟩ : Fin (n+1)) (Finset.mem_univ _)]
      · simp only [ite_eq_left rfl]
        congr 2
        apply Fin.ext
        rw [coe_finRotate]
        simp [Fin.ext_iff, hm.ne]
      · intro i _ hi
        exact ite_eq_right (fun hi' => hi (Fin.ext hi'))
    _ = _ := by
      rw [lintegral_loop hM measurable_const]
      refine lintegral_congr fun x => ?_
      rw [one_mul, show (fun y => M x n y x) = (fun y => hop L h y x)
        by ext y; simp [M,ne_of_gt hm]]
      have split : steps ν (M x) n =
          steps ν (M x) (m+1+(n-(m+1))) := by rw [Nat.add_sub_of_le hm]
      rw [split, steps_add, steps_add]
      have hlast : (fun i => M x (m+1+i)) = (fun _ => hop L h) := by
        funext i y z
        simp [M,show m+1+i ≠ m by omega]
      rw [hlast, steps_congr (ν := ν) (M := M x) (M' := fun _ => hop L h)
        (n := m) (fun i hi => by funext y z; simp [M,ne_of_lt hi])]
      rw [show steps ν (fun _ => hop L h) (n-(m+1)) (fun y => hop L h y x) =
        (fun y => hop L (((n-(m+1) : ℕ) : ℝ)*h+h) y x) from
        funext fun y => steps_hop hL hh hh _ y x]
      have hf' : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
      refine Eq.trans ?_ (steps_test hL hh m
        (hf'.mul (measurable_hop _ _ measurable_id measurable_const)) x)
      congr 2
      funext y
      simp [steps,step,M,mul_assoc,ν]

/-- At the same time slice, any two distinct legs are separated by
at least a full thermal interval in *both* directions on the ring. -/
theorem pair_mark_lt (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {j k : ℕ} (a b : Fin k) (hab : a < b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w b i - w a i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L (j*h+h) 0 ^ 2 * ENNReal.ofReal (strength v)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_ne_zero (show k ≠ 0 by omega) (Nat.succ_ne_zero j))
  let u : Fin (n+1) := Fin.cast hn (finProdFinEquiv (a,i))
  let z : Fin (n+1) := Fin.cast hn (finProdFinEquiv (b,i))
  have hu : u.val = i.val + (j+1)*a.val := rfl
  have hz : z.val = i.val + (j+1)*b.val := rfl
  have hd : u.val + (j+1) ≤ z.val := by
    rw [hu,hz,add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
  have hr : z.val + (j+1) ≤ u.val + (n+1) := by
    change k * (j+1) = n+1 at hn
    rw [hu,hz,← hn,add_assoc,add_assoc,← Nat.mul_succ, Nat.mul_comm k]
    have hb := Nat.mul_le_mul_left (j+1) b.isLt
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show z.val - u.val ≠ 0 by omega)
  have hmn : m < n := by omega
  have he : (⟨m+1,by omega⟩ : Fin (n+1)) + u = z := by
    apply Fin.ext
    rw [Fin.val_add,Nat.mod_eq_of_lt (by simp only [Fin.val_mk]; omega)]
    simp only [Fin.val_mk]
    omega
  have rot := lintegral_links_rotate (ν := volume.restrict (cell L)) (hop L h) u
    (fun w => pairValue v L (w ⟨m+1,by omega⟩ - w 0))
  simp only [he,zero_add] at rot
  unfold cellLegs
  rw [lintegral_links_blocks (hop L h) hn.symm (fun w => pairValue v L (w b i - w a i))]
  refine rot.trans_le ?_
  rw [bridge_mark hL hh hmn (fun x y => pairValue v L (y-x))
    ((measurable_pairValue hv.measurable L).comp (by fun_prop))]
  let P := pheat L (j*h+h) 0
  suffices (∫⁻ x in cell L, ∫⁻ y in cell L, hop L (m*h+h) x y *
        (pairValue v L (y-x) * hop L (((n-(m+1):ℕ):ℝ)*h+h) y x)) ≤
        ∫⁻ _x in cell L, P ^ 2 * ENNReal.ofReal (strength v) by
    rw [setLIntegral_const,volume_cell hL,mul_comm _ (ENNReal.ofReal (L ^ 3))] at this
    exact this
  refine lintegral_mono fun x => ?_
  rw [← pair_integral hv hL x, ← lintegral_const_mul _ (show Measurable fun y => pairValue v L (y-x) from
    ((measurable_pairValue hv.measurable L).comp (by fun_prop)))]
  refine lintegral_mono fun y => ?_
  have le (d : ℕ) (hd : j ≤ d) (r s : Space) : hop L (d*h+h) r s ≤ P :=
    (hop_le hL (by positivity) r s).trans (pheat_zero_anti hL (by positivity)
      (by gcongr))
  calc
    _ ≤ P * (pairValue v L (y-x) * P) := mul_le_mul' (le m (by omega) x y)
      (mul_le_mul_right (le _ (by omega) y x) _)
    _ = _ := by ring

theorem pair_mark (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {j k : ℕ} {a b : Fin k} (hab : a ≠ b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w a i - w b i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L (j*h+h) 0 ^ 2 * ENNReal.ofReal (strength v)) := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · have he (x y : Space) : pairValue v L (x-y) = pairValue v L (y-x) := by
      rw [← pairValue_neg, neg_sub]
    simp_rw [show ∀ w : Fin k → Fin (j+1) → Space,
      pairValue v L (w a i - w b i) = pairValue v L (w b i - w a i) from fun w => he _ _]
    exact pair_mark_lt hv hL hh a b h' i
  · exact pair_mark_lt hv hL hh b a h' i

end Bulk
