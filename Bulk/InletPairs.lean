module

public import Bulk.InletWrap

/-! # Pointwise comparison and integration of periodic kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def Pairs (L : ℝ) (π : Perm (Fin n)) (H : Map n) :=
  ∫⁻ P, H P (P ∘ π) ∂Measure.pi fun _ => box L

lemma take_panel {A : Map n} (ha : Measurable (Function.uncurry A))
    (L : ℝ) (π : Perm (Fin n)) :
    panel L π A = Pairs L π (wrap L A) := by
  unfold panel Pairs wrap
  symm
  refine lintegral_tsum (fun u => ?_)
  have hm : Measurable fun P : Vec Space n => (P,fun i => (P ∘ π) i + period L (u i)) := by
    unfold Function.comp
    fun_prop
  exact (ha.comp hm).aemeasurable

lemma panel_mono {A B : Map n} (h : ∀ P Q, A P Q ≤ B P Q) (L : ℝ) (π : Perm (Fin n)) :
    panel L π A ≤ panel L π B :=
  ENNReal.tsum_le_tsum fun u => lintegral_mono fun P => h _ _

def tag (D : Vec Space n → ℝ≥0∞) (A : Map n) (P Q : Vec Space n) := D P * A P Q

lemma tag_meas {A : Map n} {D : Vec Space n → ℝ≥0∞}
    (hd : Measurable D) (ha : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (tag D A)) := (hd.comp measurable_fst).mul ha

lemma wrap_tag (D : Vec Space n → ℝ≥0∞) (A : Map n) (L : ℝ) :
    wrap L (tag D A) = tag D (wrap L A) := by
  funext P Q
  simp only [wrap,tag,ENNReal.tsum_mul_left]

lemma pairs_lim (hL : 0 < L) (π : Perm (Fin n)) {A : ℕ → Map n} {B : Map n}
    (ha : ∀ j, Measurable (Function.uncurry (A j)))
    (hb : ∀ j P Q, A j P Q ≤ K) (hk : K ≠ ∞)
    (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) :
    Tendsto (fun j => Pairs L π (A j)) atTop (𝓝 (Pairs L π B)) := by
  have : IsFiniteMeasure (box L) := RareArms.isFiniteMeasure_cell L
  exact tendsto_lintegral_of_dominated_convergence (fun _ => K)
    (fun j => (ha j).comp (show Measurable fun P : Vec Space n => (P,P ∘ π) by unfold Function.comp;fun_prop))
    (fun j => .of_forall fun P => hb j _ _)
    (by rw [lintegral_const];exact ENNReal.mul_ne_top hk (measure_ne_top _ _))
    (.of_forall fun P => hc _ _)

end Bulk.Inlet
