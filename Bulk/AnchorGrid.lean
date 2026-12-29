module

public import Bulk.AnchorPlane

/-! # From fixed endpoints on the time mesh to the periodized grid kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold

lemma fixed (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (l j : ℕ) (P Q : Vec Space n) :
    (∫⁻ W : Vec (Vec Space j) n, Harbor.gas v L h l (consPath P W) Q
      ∂Measure.pi fun _ => Measure.pi fun _ => box L) =
      wrap L (Half.steps v L h l j) P Q := by
  refine Eq.trans ?_ (restore hv hh L l j P Q)
  conv_rhs => rw [volume_pi]
  exact change_family (ν:=Measure.pi fun _ : Fin j => box L) (ν':=volume)
    (D:=fun i => toro L h (P i) (Q i)) (D':=fun i => plane L h (P i) (Q i))
    (translate (j:=j) L) 0 (fun w => by funext i;simp [translate,period_zero])
    (fun i => toro_meas L h (P i) (Q i) j) (fun i => plane_meas L h (P i) (Q i) j)
    (fun i G hG => one hL hh (P i) (Q i) hG) (damp_meas hv L h l j P)
    (fun u W => stable L h l P W u)

lemma gas_meas (hv : Measurable v) (L h : ℝ) (l n j : ℕ) :
    Measurable (Function.uncurry (Harbor.gas (n:=n) (j:=j) v L h l)) := by
  unfold Function.uncurry Harbor.gas Harbor.product
  exact (Finset.measurable_prod _ fun _ _ => by fun_prop).mul
    (((Unfold.measurable_pairSum hv _ _ _).comp measurable_fst).neg.exp.ennreal_ofReal)

@[fun_prop] lemma head_meas (n j : ℕ) : Measurable (Harbor.head (n:=n) (j:=j)) := time_meas n 0

set_option maxHeartbeats 800000 in
lemma gas_comp {D : Type*} [MeasurableSpace D] (hv : Measurable v) (L h : ℝ) (l : ℕ)
    {F : D → Paths n j} {G : D → Vec Space n} (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun a => Harbor.gas v L h l (F a) (G a)) :=
  @Measurable.comp D (Paths n j × Vec Space n) ℝ≥0∞ _ _ _
    (Function.uncurry (Harbor.gas v L h l)) (fun a => (F a,G a))
    (gas_meas hv L h l n j) (hf.prodMk hg)

lemma cross (hv : Measurable v) (hL : 0 < L) (hh : 0 < h)
    (l j : ℕ) {F : Vec Space n → ℝ≥0∞} {G : Vec Space n → Vec Space n}
    (hf : Measurable F) (hg : Measurable G) :
    (∫⁻ W : Paths n j, F (Harbor.head W) * Harbor.gas v L h l W (G (Harbor.head W))
      ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ P, F P * wrap L (Half.steps v L h l j) P (G P) ∂Measure.pi fun _ => box L := by
  have hm : Measurable (fun W : Paths n j => F (Harbor.head W) *
      Harbor.gas v L h l W (G (Harbor.head W))) :=
    Measurable.mul (hf.comp (head_meas n j)) (gas_comp hv L h l
      (measurable_id (α:=Paths n j)) (hg.comp (head_meas n j)))
  refine Eq.trans (Unfold.lintegral_pi_prod (measurePreserving_cons (fun _ : Fin (j+1) => box L)) hm) ?_
  refine lintegral_congr fun P => ?_
  have he (W : Vec (Vec Space j) n) :
      Harbor.head (fun i => (Fin.cons (P i) (W i) : Leg j)) = P := by funext i;simp [Harbor.head]
  simp_rw [he]
  have hu : Measurable (fun W : Vec (Vec Space j) n => Harbor.gas v L h l (consPath P W) (G P)) :=
    gas_comp hv L h l (measurable_consPath_right (j:=j) P) (measurable_const (a:=G P))
  rw [← fixed hv hL hh l j P (G P),← lintegral_const_mul _ hu]
  <;> rfl

end Bulk.Anchor
