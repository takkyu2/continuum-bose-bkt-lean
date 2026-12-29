module

public import Bulk.BeaconDensity
public import Bulk.BeaconMoment
public import Bulk.BeaconTotal

/-! # The sampled second moment after restoring all physical paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


variable [NeZero X.N] {W : Mix n j}
  (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma cut_swap (A B : Place n) (π : Perm (Fin n)) (l : Reading X.N) :
    cutSum X W A B π l =
      ∫⁻ y, ∑ d : Finset (Fin n) × Finset (Fin n), ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
        ∫⁻ θ, observe X (W d.2) A B d.1 d.2 S.1 S.2 π l θ y := by
  have hm (d S : Finset (Fin n) × Finset (Fin n)) :
      Measurable (Function.uncurry (observe X (W d.2) A B d.1 d.2 S.1 S.2 π l)) :=
    obs_meas hv (hw d.2) (a:=fun _ => A) (e:=fun _ => B) measurable_const measurable_const
      measurable_fst measurable_snd _ _ _ _ _
  have hm' (d S : Finset (Fin n) × Finset (Fin n)) : Measurable fun y =>
      ∫⁻ θ, observe X (W d.2) A B d.1 d.2 S.1 S.2 π l θ y := (hm d S).lintegral_prod_left'
  rw [lintegral_finsetSum _ fun d _ => Finset.measurable_fun_sum _ fun S _ => hm' d S]
  unfold cutSum
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [lintegral_finsetSum _ fun S _ => hm' d S]
  exact Finset.sum_congr rfl fun S _ => lintegral_lintegral_swap (hm d S).aemeasurable

lemma cut_pairs (h : Good X H j) (ha : 0 ≤ X.α) (ha' : X.α ≤ 1) (A B : Place n)
    (π : Perm (Fin n)) :
    cutSum X W A B π .pairs ≤ cutFlags X W A B ∅ * ENNReal.ofReal (pairCost X π) := by
  rw [cut_swap hv hw,cutFlags_empty h hv hw ha ha',← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  refine le_trans ?_ (mul_le_mul_right (pair_expect ha ha' π) _)
  exact (density_moment h.toScales hv hw A B y
    (F:=fun σ => pairRate X σ π) (fun _ => ENNReal.ofReal_ne_top)).ge

lemma total_pairs (h : Good X H j) (ha : 0 ≤ X.α) (ha' : X.α ≤ 1) (T : ℝ) (J : ℕ)
    (π : Perm (Fin n)) :
    total X W T J π .pairs ≤ trace X W T J π ∅ * ENNReal.ofReal (pairCost X π) := by
  unfold total trace
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun A => ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun B => ?_
  rw [mul_assoc]
  exact mul_le_mul_right (cut_pairs hv hw h ha ha' A B π) _

end Bulk.Turn.Beacon
