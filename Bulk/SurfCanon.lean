module

public import Bulk.SurfLink

/-! # Reduction of the tilted ideal-gas partition function to cycle weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open LoopBounds BoseGas2D.Gas

def canon (L : ℝ) (M : Space → Space → ℝ≥0∞) (n : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∫⁻ X, links M π X ∂law (Half.box L) (Fin n)

lemma open_meas (L t : ℝ) (π : Perm (Fin n)) :
    Measurable (Function.uncurry (openLink L t π)) := by
  change Measurable (fun p : (Fin n → Space) × (Fin n → Space) =>
    ∏ i, pheat L t (p.2 i - p.1 (π.symm i)))
  refine measurable_fun_prod _ fun i _ => ?_
  exact (measurable_pheat L t).comp (by fun_prop)

lemma ideal_open (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    symHeat 0 L t X Y = ∑ π, openLink L t π X Y := by
  rw [ideal_heat hL ht]
  refine sum_congr rfl fun π _ => ?_
  rw [openLink,← Equiv.prod_comp π.symm]
  simp

lemma weighted (hL : 0 < L) (ht : 0 < t) (X : Fin n → Space) (c : ℝ≥0∞) :
    poly c univ (fun A => ∫⁻ Y, symHeat 0 L t X (mix A X Y) ∂law (flat L) (Fin n)) =
      ∑ π, links (link L t c) π X := by
  have hm (π : Perm (Fin n)) (A : Finset (Fin n)) :
      Measurable fun Y => openLink L t π X (mix A X Y) :=
    (open_meas L t π).comp (f:=fun Y => (X,mix A X Y))
      (measurable_const.prodMk (mix_meas A measurable_const measurable_id))
  simp_rw [ideal_open hL ht,lintegral_finsetSum _ (fun π _ => hm π _)]
  unfold poly
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun π _ => link_source hL ht π X c

lemma source_ideal (hL : 0 < L) (hT : 0 < T) (n : ℕ) (c : ℝ≥0∞) :
    source 0 L T n c = canon L (link L (1/T) c) n := by
  letI := flat_prob hL
  have ht := one_div_pos.mpr hT
  let g := fun (A : Finset (Fin n)) (X : Fin n → Space) =>
    ∫⁻ Y, symHeat 0 L (1/T) X (mix A X Y) ∂law (flat L) (Fin n)
  have hm (A) : Measurable (g A) :=
    ((measurable_symHeat Warm.zero_legal hL ht).comp
      (measurable_fst.prodMk (mix_meas A measurable_fst measurable_snd))).lintegral_prod_right'
  unfold source coeff canon
  rw [poly_mul,cellVol,Unfold.restrict_cell_pi]
  congr 1
  unfold poly
  change (∑ A ∈ univ.powerset, c ^ A.card * ∫⁻ X, g A X ∂law (Half.box L) (Fin n)) = _
  simp_rw [← lintegral_const_mul _ (hm _)]
  erw [← lintegral_finsetSum _ (fun A _ => (hm A).const_mul (c ^ A.card)),
    ← lintegral_finsetSum _ (fun π _ => measurable_links (link_meas L (1/T) c) π)]
  exact lintegral_congr fun X => weighted hL ht X c

end Bulk.Surf
