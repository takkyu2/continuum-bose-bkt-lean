module

public import Bulk.BeaconFree

/-! # A measurable estimate after restoring the frozen rows and the first marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


variable [NeZero X.N] {W : Mix n j} {R : Setting}

def cutSum (X : Par) [NeZero X.N] (W : Mix n j) (A B : Fin n → Space)
    (π : Perm (Fin n)) (l : Reading X.N) :=
  ∑ d : Finset (Fin n) × Finset (Fin n), ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
    ∫⁻ θ, ∫⁻ y, observe X (W d.2) A B d.1 d.2 S.1 S.2 π l θ y

lemma cut_flags (X : Par) [NeZero X.N] (W : Mix n j) (A B : Fin n → Space)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) :
    cutSum X W A B π (.flags V) = cutFlags X W A B V := rfl

lemma cut_count (X : Par) [NeZero X.N] (W : Mix n j) (A B : Fin n → Space)
    (π : Perm (Fin n)) : cutSum X W A B π .count = cutSum X W A B 1 .count := rfl

lemma Fits.piece [NeZero n] (h : Fits X R H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) :
    Estimate X R (fun π l => ∫⁻ θ, ∫⁻ y, observe X U A (B ∘ π) σ G S₁ S₂ π l θ y) := by
  refine Estimate.integral (f := fun θ π l => ∫⁻ y, observe X U A (B ∘ π) σ G S₁ S₂ π l θ y)
    (fun π l => ?_) (h.middle hv hU ha B σ S₁ S₂)
  have hm : Measurable (Function.uncurry (observe X U A (B ∘ π) σ G S₁ S₂ π l)) :=
    obs_meas hv hU (a:=fun _ => A) (e:=fun _ => B ∘ π) measurable_const measurable_const
      measurable_fst measurable_snd σ S₁ S₂ π l
  exact hm.lintegral_prod_right'

variable (hv : Measurable X.v) (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

include hv hw

lemma Fits.mix [NeZero n] (h : Fits X R H j) (ha : ∀ i, A i ∈ cell X.L) (B : Fin n → Space) :
    Estimate X R (fun π => cutSum X W A (B ∘ π) π) := by
  refine Estimate.sum (f := fun (d : Finset (Fin n) × Finset (Fin n)) π l =>
    ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
      ∫⁻ θ, ∫⁻ y, observe X (W d.2) A (B ∘ π) d.1 d.2 S.1 S.2 π l θ y) ?_
  intro d _
  exact Estimate.sum (f := fun (S : Finset (Fin n) × Finset (Fin n)) π l =>
    ∫⁻ θ, ∫⁻ y, observe X (W d.2) A (B ∘ π) d.1 d.2 S.1 S.2 π l θ y)
    (fun S _ => h.piece hv (hw d.2) ha B d.1 S.1 S.2)

lemma cut_meas (π : Perm (Fin n)) (l : Reading X.N) :
    Measurable fun u : Place n × Place n => cutSum X W u.1 u.2 π l := by
  refine Finset.measurable_fun_sum _ fun d _ => Finset.measurable_fun_sum _ fun S _ => ?_
  obtain ⟨hA,hB,_,hy⟩ := measurable_data (j := j) d.2
  have hm : Measurable fun x : Survive.Data n j d.2 =>
      observe X (W d.2) x.1.1.1 x.1.1.2 d.1 d.2 S.1 S.2 π l x.1.2 x.2 :=
    obs_meas hv (hw d.2) hA hB (measurable_snd.comp measurable_fst) hy d.1 S.1 S.2 π l
  exact (hm.lintegral_prod_right' (ν := volume)).lintegral_prod_right'

end Bulk.Turn.Beacon
