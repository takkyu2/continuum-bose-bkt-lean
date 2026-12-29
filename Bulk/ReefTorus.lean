module

public import Bulk.ReefPerm
public import Bulk.ReefSplit
public import Bulk.GalerkinKernel

/-! # Partial release on the torus -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

def masked (hv : IsRepulsive v) (hL : 0 < L) (_ht : 0 < t) (S : Finset (Fin n))
    (P Q : Vec Space n) :=
  ∑' u : Fin n → Fin 3 → ℤ, liftedMask v L t (cutoff hv hL) S P (fun i => Q i + period L (u i))

lemma masked_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (S : Finset (Fin n))
    {Ω : Type} [MeasurableSpace Ω] {P Q : Ω → Vec Space n} (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun w => masked hv hL ht S (P w) (Q w) := by
  obtain ⟨B,hB⟩ := retained_bound v L (cutoff hv hL) n
  have hm := Galerkin.measurable_boundedKernel (retained_meas hv _ _ S) (hB S) ht
  refine Measurable.tsum fun u => Measurable.ennreal_ofReal ?_
  exact hm.comp (hP.prodMk (by fun_prop : Measurable fun w i => Q w i + period L (u i)))

lemma masked_empty (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (P Q : Vec Space n) :
    masked hv hL ht ∅ P Q = (Half.heat hv hL ht n).1 P Q := by
  simp only [masked,lift_empty hv hL ht,heat_sum]

lemma masked_rel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (S : Finset (Fin n))
    (P Q : Vec Space n) (σ : Perm (Fin n)) :
    masked hv hL ht S (P ∘ σ) (Q ∘ σ) = masked hv hL ht (S.image σ) P Q := by
  rw [masked,masked,← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 3 → ℤ))).tsum_eq]
  refine tsum_congr fun u => ?_
  exact lift_rel hv L ht _ S P (fun i => Q i + period L (u i)) σ

lemma masked_split (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {D : Finset (Fin (n+1))} (hD : 0 ∈ D) (P Q : Vec Space (n+1)) :
    masked hv hL ht D P Q = pheat L t (Q 0-P 0) * masked hv hL ht (lower D) (drop P) (drop Q) := by
  rw [masked,masked,pheat,← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun Z => ?_
  rw [lift_split hv L ht _ hD]
  simp only [walk,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,drop,Function.comp_def,
    add_sub_right_comm]

end Bulk.Reef
