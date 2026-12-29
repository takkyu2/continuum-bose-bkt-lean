module

public import Bulk.InletPanel

/-! # Periodic kernels before and after the mesh limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

abbrev Map (n : ℕ) := Vec Space n → Vec Space n → ℝ≥0∞

def wrap (L : ℝ) (A : Map n) (P Q : Vec Space n) :=
  ∑' u : Fin n → Fin 3 → ℤ, A P (fun i => Q i + period L (u i))

lemma wrap_meas {A : Map n} (ha : Measurable (Function.uncurry A)) (L : ℝ) :
    Measurable (Function.uncurry (wrap L A)) :=
  Measurable.tsum fun u => ha.comp (show Measurable fun w : Vec Space n × Vec Space n =>
    (w.1,fun i => w.2 i + period L (u i)) by fun_prop)

def free (t : ℝ) (P Q : Vec Space n) := ENNReal.ofReal (freeKernel t P Q)

lemma wrap_free (hL : 0 < L) (ht : 0 < t) (P Q : Vec Space n) :
    wrap L (free t) P Q ≤ pheat L t 0 ^ n := by
  simp only [wrap,free,Unfold.ofReal_freeKernel ht,add_sub_right_comm]
  rw [← Limit.ennreal_prod_tsum n (fun i u => ENNReal.ofReal (Bulk.heat t (Q i-P i+period L u)))]
  simpa [pheat] using (prod_le_prod' (s:=univ) (fun i _ => pheat_le_zero hL ht (Q i - P i)))

lemma wrap_lim (hL : 0 < L) (ht : 0 < t) {A : ℕ → Map n} {B : Map n}
    (hb : ∀ j P Q, A j P Q ≤ free t P Q)
    (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) (P Q : Vec Space n) :
    Tendsto (fun j => wrap L (A j) P Q) atTop (𝓝 (wrap L B P Q)) := by
  let Z := fun (u : Fin n → Fin 3 → ℤ) i => Q i + period L (u i)
  have hf := (wrap_free hL ht P Q).trans_lt (ENNReal.pow_ne_top (pheat_ne_top hL ht 0)).lt_top
  unfold wrap
  simp_rw [← lintegral_count]
  exact tendsto_lintegral_of_dominated_convergence (fun u => free t P (Z u))
    (fun _ => measurable_of_countable _) (fun j => .of_forall fun u => hb j P (Z u))
    (by rw [lintegral_count];exact hf.ne) (.of_forall fun u => hc P (Z u))

end Bulk.Inlet
