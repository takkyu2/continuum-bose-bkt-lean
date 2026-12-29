module

public import Bulk.QuartzTotal

/-! # Summing the remaining part of the period at prescribed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quartz
open MeasureTheory Set Classical Block Route Survive Turn Turn.Beacon Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}
open Cut Limit
open scoped Nat


def links (E : Event) (X : Par) (j : ℕ) (T : ℝ) (J : ℕ) (A B : Place n) :=
  ∑ π, pchain E X j T J π A B

lemma links_meas (E : Event) (hv : Measurable X.v) (j : ℕ) (T : ℝ) (J : ℕ) :
    Measurable fun z : Place n × Place n => links E X j T J z.1 z.2 :=
  Finset.measurable_fun_sum _ fun π _ => measurable_pchain hv j T J π

lemma links_le (E : Event) (X : Par) (j : ℕ) (T : ℝ) (J : ℕ) (A B : Place n) :
    links E X j T J A B ≤ restWeight X.v X.L T X.m J (j+1) B A :=
  by
    change _ ≤ ∑ π : Perm (Fin n), chain X j T J π A B
    unfold links pchain chain
    exact Finset.sum_le_sum fun π _ => tsum_le_tsum fun u => by unfold Pinned.keep;split <;> simp

variable [NeZero X.N] {W : Mix n j} (hv : Measurable X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (W G))
include hv hw

lemma linked (E : Event) (T : ℝ) (J : ℕ) (l : Reading X.N)
    (hl : ∀ A B (π : Perm (Fin n)), cutSum X W A B π l = cutSum X W A B 1 l) :
    ∑ π, total E X W T J π l =
      ∫⁻ A, ∫⁻ B, links E X j T J A B *
        cutSum X W A B 1 l ∂volume ∂cellVol X.L n := by
  have hm (π : Perm (Fin n)) : Measurable fun u : Place n × Place n =>
      pchain E X j T J π u.1 u.2 * cutSum X W u.1 u.2 1 l :=
    (measurable_pchain (D:=E) hv j T J π).mul (cut_meas hv hw 1 l)
  have h1 (π : Perm (Fin n)) : Measurable fun A : Place n =>
      ∫⁻ B, pchain E X j T J π A B * cutSum X W A B 1 l := (hm π).lintegral_prod_right'
  unfold total
  simp only [hl]
  rw [← lintegral_finsetSum _ fun π _ => h1 π]
  refine lintegral_congr fun A => ?_
  have h2 (π : Perm (Fin n)) : Measurable fun B : Place n =>
      pchain E X j T J π A B * cutSum X W A B 1 l := (hm π).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun π _ => h2 π]
  exact lintegral_congr fun B => (Finset.sum_mul _ (fun π => pchain E X j T J π A B) _).symm

end Bulk.Quartz
