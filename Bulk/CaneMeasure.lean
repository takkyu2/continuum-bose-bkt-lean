module

public import Bulk.CaneCloud

/-! # Realizing the outer field by a measure of ball centres -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def centres (R : ℝ) (o : Space) : Measure Space :=
  Measure.dirac o + Measure.map (fun z => o-z) (volume.withDensity (walk (R^2) 0))

lemma centres_mass (hR : 0 < R) (o : Space) : centres R o Set.univ = 2 := by
  rw [centres,add_apply,Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,walk_int (pow_pos hR 2)]
  simp;norm_num

lemma centres_int (L R : ℝ) (o p : Space) :
    (∫⁻ z, disk L (4*R) z p ∂centres R o) = disk L (4*R) o p + mix L R o p := by
  have hm : Measurable (fun z => disk L (4*R) z p) := by fun_prop
  have ha : Measurable (fun z => disk L (4*R) (o-z) p) := by fun_prop
  rw [centres,lintegral_add_measure,lintegral_dirac,lintegral_map hm (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) ha]
  rfl

lemma represent (L : ℝ) (hR : 0 < R) (O : Fin m → Space) :
    ∃ ν : Measure Space, IsFiniteMeasure ν ∧ (ν Set.univ).toReal = m*2 ∧
      ∀ p, cloud L R O p = ∫⁻ z, disk L (4*R) z p ∂ν := by
  let ν := Measure.sum fun j => centres R (O j)
  have hv : ν Set.univ = (m:ℝ≥0∞)*2 := by
    simp only [ν,Measure.sum_apply _ MeasurableSet.univ,centres_mass hR,tsum_fintype,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨ν,⟨by rw [hv];finiteness⟩,by rw [hv];simp,?_⟩
  intro p
  simp only [ν,lintegral_sum_measure,tsum_fintype,centres_int,cloud]

end Bulk.Cane
