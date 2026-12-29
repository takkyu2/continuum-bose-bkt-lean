module

public import Bulk.LockInterior

/-! # Finite-dimensional marginals of the permutation paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lock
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
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

lemma product_lim {ι : Type*} {F : ℕ → ι → ℝ≥0∞} {G : ι → ℝ≥0∞}
    (h : ∀ i, Tendsto (fun j => F j i) atTop (𝓝 (G i))) (hg : ∀ i, G i ≠ ∞)
    (S : Finset ι) :
    Tendsto (fun j => ∏ i ∈ S, F j i) atTop (𝓝 (∏ i ∈ S, G i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact ENNReal.Tendsto.mul (h i) (Or.inr (ENNReal.prod_ne_top fun i _ => hg i))
      ih (Or.inr (hg i))

def integral (L : ℝ) (π : Perm (Fin n)) (F : Paths n k → ℝ≥0∞) (B : Inlet.Map n) :=
  ∫⁻ P : Table n k, F (value P) * cycle B π P
    ∂Measure.pi fun _ => Measure.pi fun _ => box L

lemma integral_lim (L : ℝ) (π : Perm (Fin n)) {F : Paths n k → ℝ≥0∞}
    (hf : Measurable F) (hu : ∀ Y, F Y ≤ 1) {A : ℕ → Inlet.Map n} {B : Inlet.Map n}
    (hA : ∀ j, Measurable (Function.uncurry (A j))) (ha : ∀ j P Q, A j P Q ≤ K)
    (hk : K ≠ ∞) (hc : ∀ P Q, Tendsto (fun j => A j P Q) atTop (𝓝 (B P Q))) :
    Tendsto (fun j => integral L π F (A j)) atTop (𝓝 (integral L π F B)) := by
  have : IsFiniteMeasure (box L) := RareArms.isFiniteMeasure_cell L
  have hb (P Q) : B P Q ≠ ∞ :=
    ((le_of_tendsto (hc P Q) (.of_forall fun j => ha j P Q)).trans_lt hk.lt_top).ne
  unfold integral
  refine tendsto_lintegral_of_dominated_convergence (fun _ => K^(k+1))
    (fun j => (hf.comp (value_meas n k)).mul (cycle_meas (hA j) π))
    (fun j => .of_forall fun P => (mul_le_of_le_one_left' (hu _)).trans ?_)
    (by rw [lintegral_const];exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hk) (measure_ne_top _ _))
    (.of_forall fun P => ?_)
  · exact (prod_le_prod' (g:=fun _ => K) fun _ _ => ha j _ _).trans_eq (by simp)
  exact ENNReal.Tendsto.const_mul (product_lim (fun u => hc (P u) (after π P u))
    (fun _ => hb _ _) univ) (Or.inr ((hu _).trans_lt ENNReal.one_lt_top).ne)

def obs (L : ℝ) (n k : ℕ) (F : Perm (Fin n) → Paths n k → ℝ≥0∞) (B : Inlet.Map n) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π, integral L π (F π) B

lemma obs_limit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {F : Perm (Fin n) → Paths n k → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) (hu : ∀ π Y, F π Y ≤ 1) :
    Tendsto (fun j => obs L n k F (wrap L (meshMap hv hL t n j))) atTop
      (𝓝 (obs L n k F (wrap L (lifted v L t)))) := by
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun π _ => ?_)
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)))
  refine integral_lim L π (hf π) (hu π) (fun j => wrap_meas (mesh_meas hv hL t n j) L)
    ?_ (ENNReal.pow_ne_top (n:=n) (pheat_ne_top hL ht 0))
    (wrap_lim hL ht (mesh_bound hv hL ht n) (limit_steps hv hL ht))
  exact fun j P Q => (ENNReal.tsum_le_tsum fun _ => mesh_bound hv hL ht n j _ _).trans (wrap_free hL ht P Q)

end Bulk.Lock
