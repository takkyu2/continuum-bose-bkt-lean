module

public import Bulk.BrookOne

/-! # The two-position marginal factors over the complementary arcs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds

lemma two_marks (A : Ker μ) (hm : m < n) (F : Space → Space → ℝ≥0∞)
    (hf : Measurable (Function.uncurry F)) :
    ∫⁻ w, links A.1 (finRotate (n+1)) w * F (w 0) (w ⟨m+1,by omega⟩)
        ∂(Measure.pi fun _ => μ) =
    ∫⁻ x, ∫⁻ y, (run A (m+1)).1 x y *
      (F x y * (run A (n-(m+1)+1)).1 y x) ∂μ ∂μ := by
  let M (x : Space) (i : ℕ) (y z : Space) :=
    A.1 y z * (if i = m then F x z else 1)
  have hM : ∀ i, Measurable fun p : Space × Space × Space => M p.1 i p.2.1 p.2.2 := by
    intro i
    refine (A.measurable_comp (by fun_prop) (by fun_prop)).mul ?_
    by_cases hi : i = m
    · simp only [ite_eq_left hi]
      exact hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · simp only [ite_eq_right hi]
      exact measurable_const
  calc
    _ = ∫⁻ w : Fin (n+1) → Space, 1 * ∏ i : Fin (n+1),
        M (w 0) i (w i) (w (finRotate (n+1) i)) ∂(Measure.pi fun _ => μ) := by
      refine lintegral_congr fun w => ?_
      simp only [M,one_mul,Finset.prod_mul_distrib,links]
      congr 1
      rw [Finset.prod_eq_single_of_mem (⟨m,by omega⟩ : Fin (n+1)) (Finset.mem_univ _)]
      · rw [if_pos (show (⟨m,by omega⟩ : Fin (n+1)).val = m from rfl)]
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
        (fun y => (run A (n-(m+1)+1)).1 y x) from
        funext fun y => steps_end A _ y x]
      have hf' : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
      refine Eq.trans ?_ (steps_F A m
        (hf'.mul ((run A (n-(m+1)+1)).measurable_comp measurable_id measurable_const)) x)
      congr 2
      funext y
      simp [steps,step,M,mul_assoc]

end Bulk.Brook
