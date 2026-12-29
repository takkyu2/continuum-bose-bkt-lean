module

public import Bulk.WalkBasic

/-! # Linearity in the marks and the original density -/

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


lemma linear (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ)
    (a : ι → ℝ≥0∞) (S : Finset ι) (F : ι → Test n j) (hf : ∀ i, Detect (F i)) :
    mean hv hL T α (fun W π P => ∑ i ∈ S, a i * F i W π P) =
      ∑ i ∈ S, a i * mean hv hL T α (F i) := by
  have he (W : Finset (Fin n)) := combine hv hL T n j a S
    (fun i => F i W) (fun i => hf i W)
  simp only [mean,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma plus (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ) {F R : Test n j}
    (hf : Detect F) (hr : Detect R) :
    mean hv hL T α (fun W π P => F W π P + R W π P) =
      mean hv hL T α F + mean hv hL T α R := by
  have hg (i : Bool) : Detect (if i then R else F) := by cases i <;> assumption
  have he := linear hv hL T α (fun _ => 1) univ (fun i : Bool => if i then R else F) hg
  simpa [Fintype.sum_bool,add_comm] using he

lemma marks (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ) {F : Test n j} (hf : Detect F) :
    mean hv hL T α F = sample hv hL T n j (fun π P =>
      ∑ W, ENNReal.ofReal (markWeight α W) * F W π P) :=
  (combine hv hL T n j (fun W => ENNReal.ofReal (markWeight α W)) univ F hf).symm

end Bulk.Walk
