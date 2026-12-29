module

public import Bulk.WalkRisk

/-! # Bounding a joint event by its restriction to a separated subset -/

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


def risk (L h B r u H b D : ℝ) (c k : ℕ) (O : Point → Space) : Risk n j :=
  fun W => poor L h B r u H b D c k W O

lemma event (L h B r u H b D : ℝ) (c k : ℕ) (O : Point → Space) :
    Event (risk (n:=n) (j:=j) L h B r u H b D c k O) :=
  fun W π _ => poor_meas ..

lemma sample_le (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (n j : ℕ)
    {F R : Perm (Fin n) → Paths n j → ℝ≥0∞}
    (he : ∀ π P, F π P ≤ R π P) :
    sample hv hL T n j F ≤ sample hv hL T n j R := by
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  exact sum_le_sum fun π _ => mul_le_mul_left (he π P) _

lemma subset (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (n j c k : ℕ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (h B r u H b D : ℝ) {Z : Fin m → Space}
    (hz : ∀ i, ∃ z ∈ I, Z i = O z) :
    mean hv hL T α (Loss (n:=n) (j:=j) (risk L h B r u H b D c k O) I) ≤
      sample hv hL T n j (Road.bill L h B r u H b D c α Z (k+1)) := by
  rw [marks hv hL T α ((event (n:=n) (j:=j) L h B r u H b D c k O).miss I)]
  refine sample_le hv hL T n j fun π P => ?_
  have hw := Sail.law (ι:=Fin n) ha ha'
  rw [Road.bill,chance,avg,ENNReal.ofReal_sum_of_nonneg
    (fun W _ => mul_nonneg (hw.nn W) (mark_nn _))]
  refine sum_le_sum fun W _ => ?_
  rw [ENNReal.ofReal_mul (hw.nn W)]
  refine mul_le_mul_right ?_ _
  unfold Loss miss
  split
  · rename_i hu
    have hf : Road.Few L h B r u H b D c Z (k+1) π P W := by
      intro i
      obtain ⟨z,he,he'⟩ := hz i
      rw [he']
      exact Nat.cast_lt.mpr (hu z he)
    rw [mark_true hf,ENNReal.ofReal_one]
  exact bot_le

end Bulk.Walk
