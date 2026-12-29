module

public import Bulk.MooringArc
public import Bulk.BrookTwo

/-! # One or two marked states on a cycle with a general state space -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.ChannelLoop
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {ν : Measure Space} [SigmaFinite ν] {m n i k r l : ℕ}
    {A : Ker μ} {F : S → S → ℝ≥0∞} {U V : ℝ≥0∞}


/- Extension of Brook.one_mark and Brook.two_marks to states carrying entire paths. -/
def line (A : Ker μ) (n : ℕ) := pw A (n-1)

lemma steps_end (A : Ker μ) (j : ℕ) (x y : S) :
    steps μ (fun _ => A.1) j (fun z => A.1 z y) x = (line A (j+1)).1 x y := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [steps,step]
    simp_rw [ih]
    rfl

lemma steps_F (A : Ker μ) (j : ℕ) {F : S → ℝ≥0∞} (hF : Measurable F) (x : S) :
    steps μ (fun _ => A.1) j (step μ A.1 F) x =
      ∫⁻ y, (line A (j+1)).1 x y * F y ∂μ := by
  let B : Ker μ := ⟨fun x _ => F x,hF.comp measurable_fst⟩
  change _ = (line A (j+1)*B).1 x x
  suffices ∀ z, steps μ (fun _ => A.1) j (step μ A.1 F) z =
      (pw A j * B).1 z x from this x
  induction j with
  | zero => intro z; rfl
  | succ j ih =>
    intro z
    rw [pw,mul_assoc,steps,step,Chessboard.mul_apply]
    exact lintegral_congr fun y => congrArg _ (ih y)

lemma one_mark (A : Ker μ) (i : Fin (n+1)) {F : S → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, links A.1 (finRotate (n+1)) w * F (w i) ∂Measure.pi fun _ => μ) =
      ∫⁻ x, F x * (line A (n+1)).1 x x ∂μ := by
  have hr := lintegral_links_rotate (ν:=μ) A.1 i (fun w => F (w 0))
  simp only [zero_add] at hr
  refine hr.trans ?_
  simp_rw [mul_comm (links _ _ _)]
  have h := lintegral_loop (ν:=μ) (M:=fun _ _ => A.1)
    (fun _ => A.measurable_comp (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)) hf n
  simp_rw [steps_end] at h
  exact h

lemma two_marks (A : Ker μ) (hm : m < n) (F : S → S → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    ∫⁻ w, links A.1 (finRotate (n+1)) w * F (w 0) (w ⟨m+1,by omega⟩)
        ∂(Measure.pi fun _ => μ) =
    ∫⁻ x, ∫⁻ y, (line A (m+1)).1 x y *
      (F x y * (line A (n-(m+1)+1)).1 y x) ∂μ ∂μ := by
  let M (x : S) (i : ℕ) (y z : S) :=
    A.1 y z * (if i = m then F x z else 1)
  have hM : ∀ i, Measurable fun p : S × S × S => M p.1 i p.2.1 p.2.2 := by
    intro i
    refine (A.measurable_comp (by fun_prop) (by fun_prop)).mul ?_
    by_cases hi : i = m
    · simp only [ite_eq_left hi]
      exact hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · simp only [ite_eq_right hi]
      exact measurable_const
  calc
    _ = ∫⁻ w : Fin (n+1) → S, 1 * ∏ i : Fin (n+1),
        M (w 0) i (w i) (w (finRotate (n+1) i)) ∂(Measure.pi fun _ => μ) := by
      refine lintegral_congr fun w => ?_
      simp only [M,one_mul,Finset.prod_mul_distrib,links]
      congr 1
      rw [Finset.prod_eq_single_of_mem (⟨m,by omega⟩ : Fin (n+1)) (Finset.mem_univ _)]
      · rw [ite_eq_left (show (⟨m,by omega⟩ : Fin (n+1)).val = m from rfl)]
        congr 2
        apply Fin.ext
        rw [coe_finRotate]
        simp [Fin.ext_iff, hm.ne]
      · intro i _ hi
        exact ite_eq_right (fun hi' => hi (Fin.ext hi'))
    _ = _ := by
      rw [lintegral_loop hM measurable_const]
      refine lintegral_congr fun x => ?_
      rw [one_mul, show (fun y => M x n y x) = (fun y => A.1 y x)
        by ext y; simp [M,ne_of_gt hm]]
      have split : steps μ (M x) n =
          steps μ (M x) (m+1+(n-(m+1))) := by rw [Nat.add_sub_of_le hm]
      rw [split, steps_add, steps_add]
      have hlast : (fun i => M x (m+1+i)) = (fun _ => A.1) := by
        funext i y z
        simp [M,show m+1+i ≠ m by omega]
      rw [hlast, steps_congr (ν := μ) (M := M x) (M' := fun _ => A.1)
        (n := m) (fun i hi => by funext y z; simp [M,ne_of_lt hi])]
      rw [show steps μ (fun _ => A.1) (n-(m+1)) (fun y => A.1 y x) =
        (fun y => (line A (n-(m+1)+1)).1 y x) from
        funext fun y => steps_end A _ y x]
      have hf' : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
      refine Eq.trans ?_ (steps_F A m
        (hf'.mul ((line A (n-(m+1)+1)).measurable_comp measurable_id measurable_const)) x)
      congr 2
      funext y
      simp [steps,step,M,mul_assoc]

end Bulk.ChannelLoop
