module

public import Bulk.ReefAlong

/-! # Integration of the comparisons on a fixed time grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Cut
variable {D : Finset (Fin (n+1))}

def path (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (S : Finset (Fin n)) (Q : Vec Space n)
    (W : Paths n j) :=
  pathWeight (retained v L m S) h W Q

def sliced (v : Space → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (S : Finset (Fin n)) (P Q : Vec Space n) :=
  ∫⁻ Z : Vec (Fin j → Space) n, path v L h m S Q (consPath P Z)

lemma path_meas (hv : IsRepulsive v) (L h : ℝ) (m j : ℕ) (S : Finset (Fin n))
    (P Q : Vec Space n) :
    Measurable fun Z : Vec (Fin j → Space) n => path v L h m S Q (consPath P Z) :=
  (measurable_pathWeight (retained_meas hv _ _ _) h _ _).comp (measurable_consPath_right P)

lemma path_expand (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (S : Finset (Fin n)) (Q : Vec Space n)
    (W : Paths n j) : path v L h m S Q W =
      (∏ i, legKernel (Bulk.heat h) (W i) (fun _ => Q i)) * discount v L h m S W := by
  rw [path,pathWeight,discount,toll,neg_mul]
  rfl

lemma sliced_mono (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m j : ℕ)
    (P Q : Vec Space n) (hSU : S ⊆ U) :
    sliced v L h m j S P Q ≤ sliced v L h m j U P Q := by
  refine lintegral_mono fun W => ?_
  simp only [path_expand,discount]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (toll_mono _ _ hh _ _ hSU)))) _

theorem sliced_count (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (m j : ℕ)
    (P Q : Vec Space (n+1)) (D : Finset (Fin (n+1))) :
    (∑ i ∈ D, sliced v L h m j {i} P Q) + 2*sliced v L h m j ∅ P Q ≤
      D.card * sliced v L h m j ∅ P Q + 2*sliced v L h m j D P Q := by
  have hm := fun S => path_meas hv L h m j S P Q
  unfold sliced
  rw [← lintegral_finsetSum _ (fun i _ => hm {i}),
    ← lintegral_const_mul 2 (hm ∅),← lintegral_const_mul _ (hm ∅),
    ← lintegral_const_mul 2 (hm D),← lintegral_add_right _ ((hm ∅).const_mul 2),
    ← lintegral_add_right _ ((hm D).const_mul 2)]
  refine lintegral_mono fun Z => ?_
  let B := ∏ i, legKernel (Bulk.heat h) (consPath P Z i) (fun _ => Q i)
  simp only [path_expand,← mul_sum]
  have he := mul_le_mul_right (discount_count v L hh m D (consPath P Z)) B
  unfold B at he
  rw [mul_add,mul_add] at he
  convert he using 1 <;> ring

end Bulk.Reef
