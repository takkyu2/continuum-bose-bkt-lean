module

public import Bulk.TurnReturn
public import Bulk.Extraction

/-! # Cut densities for exact sets of flagged cells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

def atom (X : Par) [NeZero X.N] (W : Mix n j) (A B : Place n)
    (F : Finset (Vertex X.N)) :=
  ∑ d : Finset (Fin n) × Finset (Fin n), ∑ S ∈ d.2.powerset ×ˢ d.2.powerset,
    ∫⁻ θ, (piece X (W d.2) d.1 d.2 S.1 S.2 A B (outer d.2 θ)).mass X.L X.r₀ F

variable [NeZero X.N] {W : Mix n j} (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))

lemma row_sum {Ω β α : Type} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure β}
    (s : Finset α) (f : Ω → β → ℝ≥0∞) (g : Ω → β → α → ℝ≥0∞)
    (hg : ∀ a, Measurable fun x : Ω × β => g x.1 x.2 a)
    (he : ∀ x t, f x t = ∑ a ∈ s, g x t a) (x : Ω) :
    (∫⁻ t, f x t ∂μ) = ∑ a ∈ s, ∫⁻ t, g x t a ∂μ := by
  have hm (a) : Measurable fun t => g x t a := (hg a).comp measurable_prodMk_left
  simp_rw [he]
  exact lintegral_finsetSum _ fun a _ => hm a

include hv hw

lemma meas_piece (G σ S₁ S₂ : Finset (Fin n)) (F : Finset (Vertex X.N)) :
    Measurable fun u : (Place n × Place n) ×
      ((Gᶜ : Finset (Fin n)) → (Fin j → Space) × (Fin j → Space)) =>
      (piece X (W G) σ G S₁ S₂ u.1.1 u.1.2 (outer G u.2)).mass X.L X.r₀ F :=
  Extraction.measurable_mass (fun u : (Place n × Place n) ×
      ((Gᶜ : Finset (Fin n)) → (Fin j → Space) × (Fin j → Space)) =>
      piece X (W G) σ G S₁ S₂ u.1.1 u.1.2 (outer G u.2)) _ _
    (measurable_density_data hv (hw G) σ S₁ S₂)
    (measurableSet_flag_data hv (W G) σ S₁ S₂) F

lemma meas_atom (F : Finset (Vertex X.N)) :
    Measurable fun u : Place n × Place n => atom X W u.1 u.2 F :=
  Finset.measurable_fun_sum _ fun d _ => Finset.measurable_fun_sum _ fun S _ =>
    (meas_piece hv hw d.2 d.1 S.1 S.2 F).lintegral_prod_right'

lemma atom_row (A B : Place n) (V : Finset (Vertex X.N)) (G σ S₁ S₂ : Finset (Fin n)) :
    (∫⁻ θ, ∫⁻ y, flagged X (W G) V A B σ G S₁ S₂ θ y) =
      ∑ F with V ⊆ F, ∫⁻ θ, (piece X (W G) σ G S₁ S₂ A B (outer G θ)).mass X.L X.r₀ F := by
  exact row_sum (Ω := Place n × Place n) (Finset.univ.filter fun F => V ⊆ F)
    (fun x θ => ∫⁻ y, flagged X (W G) V x.1 x.2 σ G S₁ S₂ θ y)
    (fun x θ F => (piece X (W G) σ G S₁ S₂ x.1 x.2 (outer G θ)).mass X.L X.r₀ F)
    (meas_piece hv hw G σ S₁ S₂)
    (fun x θ => (sum_mass_piece hv (hw G) V x.1 x.2 σ S₁ S₂ θ).symm) (A,B)

lemma atom_sum (A B : Place n) (V : Finset (Vertex X.N)) :
    cutFlags X W A B V = ∑ F with V ⊆ F, atom X W A B F := by
  unfold cutFlags atom
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact atom_row hv hw A B V d.2 d.1 S.1 S.2

end Bulk.Pinned
