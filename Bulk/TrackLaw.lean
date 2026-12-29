module

public import Bulk.GaugeIntegral
public import Bulk.JunctionBoth

/-! # Distribution of the unusable grid vertices in the marked gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Track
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
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}


def mass (g : ℕ) [NeZero g] (hv : IsRepulsive v) (hL : 0 < L) (T α : ℝ)
    (J : Walk.Risk n j) (F : Finset (Vertex g)) :=
  Walk.mean hv hL T α (fun W π P => onSet (J W π P) F)

lemma law (he : Walk.Event J₀) (K : Finset (Vertex g) → ℝ≥0∞) :
    (∑ F, mass g hv hL T α J₀ F * K F) =
      Walk.mean hv hL T α (fun W π P => K (Dial.erase g (J₀ W π P))) := by
  let R := fun F : Finset (Vertex g) => fun W π P => onSet (J₀ W π P) F
  have hr (F) : Detect (R F) := fun W π => flag_meas _ (he W π) _
  have hh := Walk.linear hv hL T α K univ R hr
  simp only [R,Gauge.finite_sum] at hh
  rw [hh]
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma sum_mass (g : ℕ) [NeZero g] (he : Walk.Event J₀) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∑ F, mass g hv hL T α J₀ F = sample hv hL T n j (fun _ _ => 1) := by
  simpa only [mul_one] using (law (g:=g) (hv:=hv) (hL:=hL) (T:=T) (α:=α) he
    (fun _ => 1)).trans (Walk.constant hv hL T ha ha' _)

lemma subset_mass (he : Walk.Event J₀) (I : Finset (Vertex g)) :
    (∑ F with I ⊆ F, mass g hv hL T α J₀ F) =
      Walk.mean hv hL T α (Loss J₀ (I.image Rail.index)) := by
  have hh := law (hv:=hv) (hL:=hL) (T:=T) (α:=α) he
    (fun F : Finset (Vertex g) => if I ⊆ F then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at hh
  rw [hh]
  have eq (J : Point → Prop) :
      I ⊆ Dial.erase g J ↔ ∀ z ∈ I.image Rail.index, J z := by
    rw [forall_mem_image]
    simp only [Finset.subset_iff,Dial.erase,mem_filter,mem_univ,true_and]
  unfold Walk.Loss Walk.miss
  simp only [eq]

end Bulk.Track
