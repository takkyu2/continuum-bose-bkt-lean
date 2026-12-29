module

public import Bulk.SideAll

/-! # Linear combinations of observables on the marked mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}


abbrev Test (n j : ℕ) := Finset (Fin n) → Perm (Fin n) → Paths n j → ℝ≥0∞

def Detect (F : Test n j) := ∀ W π, Measurable (F W π)

def mean (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ) (F : Test n j) :=
  ∑ W, ENNReal.ofReal (markWeight α W) * sample hv hL T n j (F W)

lemma mono (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ) {F R : Test n j}
    (h : ∀ W π P, F W π P ≤ R W π P) :
    mean hv hL T α F ≤ mean hv hL T α R := by
  refine sum_le_sum fun W _ => mul_le_mul_right (mul_le_mul_right (lintegral_mono fun P => ?_) _) _
  exact sum_le_sum fun π _ => mul_le_mul_left (h W π P) _

lemma constant (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (F : Perm (Fin n) → Paths n j → ℝ≥0∞) :
    mean hv hL T α (fun _ => F) = sample hv hL T n j F := by
  have hm := Sail.law (ι:=Fin n) ha ha'
  rw [mean,← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun W _ => hm.nn W),
    hm.prob,ENNReal.ofReal_one,one_mul]

lemma combine (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (n j : ℕ)
    (a : ι → ℝ≥0∞) (S : Finset ι)
    (F : ι → Perm (Fin n) → Paths n j → ℝ≥0∞)
    (hf : ∀ i, ∀ π, Measurable (F i π)) :
    sample hv hL T n j (fun π P => ∑ i ∈ S, a i * F i π P) =
      ∑ i ∈ S, a i * sample hv hL T n j (F i) := by
  let h := (1/T)/((j:ℝ)+1)
  let l := Kernel.cutoff hv hL
  have hm (i : ι) : Measurable (fun P : Paths n j => ∑ π, F i π P * Harbor.full v L h l π P) :=
    Finset.measurable_sum _ fun π _ => (hf i π).mul (Harbor.full_meas hv.measurable ..)
  unfold sample Anchor.grid
  simp only [sum_mul,mul_assoc]
  simp_rw [sum_comm (s:=univ) (t:=S),← mul_sum]
  rw [lintegral_finsetSum _ (fun i _ => (hm i).const_mul (a i)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hm i),mul_left_comm]

end Bulk.Walk
