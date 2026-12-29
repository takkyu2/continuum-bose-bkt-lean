module

public import Bulk.CurrentCompare
public import Bulk.CurrentDiscrete

/-! # Propagating a bound simultaneously at every lower particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

lemma one_step (h : Plan hv hL (one_div_pos.mpr hT) s ε k u H U B (ENNReal.ofReal r₀))
    (hr : 0 ≤ r₀) (hx : 0 ≤ x) (hf : Measurable f) (h₀ : ∀ p, 0 ≤ f p)
    (hd : ∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, disk L s z p ∂ν)
    (hb : 0 ≤ b) (hab : b ≤ a) (hu : ∀ p, tilt x a f p ≤ U)
    (hs : (a-b)*((ν Set.univ).toReal*r₀) ≤ 1/2)
    (hV : ∀ j ≤ n, total v L (1/T) (tilt x b f) j ≤ V) :
    ∀ j ≤ n, total v L (1/T) (tilt x a f) j ≤
      ENNReal.ofReal (Real.exp (2*((a-b)*((ν Set.univ).toReal*r₀))))*V := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (range (n+1))
    (total v L (1/T) (tilt x a f)) (nonempty_range_iff.mpr (by omega))
  have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
  have hg := sub_nonneg.mpr hab
  intro j hj
  refine (hmax _ (mem_range.mpr (by omega))).trans
    (small_step (total_finite hv hL hT hu h.fin _) (by positivity) hs ?_)
  have he := total_step h hx hf h₀ hd hb hab hu m
    (fun i hi => hmax _ (mem_range.mpr (by omega)))
  rw [ENNReal.ofReal_mul hg,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _),mul_assoc,mul_assoc]
  exact he.trans (add_le_add (hV _ hm') le_rfl)

end Bulk.Current
