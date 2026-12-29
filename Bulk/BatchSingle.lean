module

public import Bulk.BatchPrice
public import Bulk.BatchAdmits
public import Bulk.BatchCompose
public import Bulk.BatchReserve

/-! # One batch with all other labels held fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic
variable {m n k N K M B : ℕ} {L r s ν lam p : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}
  {a : Fin n → Fin 3 → ℤ} {F : Finset (Vertex N)} {J : Edge N → Finset (Fin k)}

/-- Only one batch is required to survive a fixed loss of density. -/
structure Layer (N : ℕ) [NeZero N] (K M B : ℕ) (s r ν lam p : ℝ) : Prop where
  side : 0 < s
  rad : 0 < r
  small : r ≤ s
  rare : 0 ≤ p
  cube : K * (64 * r ^ 3) ≤ ν * s ^ 3
  pos : 1 ≤ B
  law : Choice.Admits M K B s r ν lam p N

variable [NeZero N] {z : Space} {d : Fin 3}

lemma angular_score (hz : |z d| ≤ 1/2) (M b : ℕ) (s L : ℝ)
    (a : Fin k → Fin 3 → ℤ) :
    (Vector.angular M b z d hz).score N s L a = line z L := by
  funext y
  simp only [Test.score,Test.route,Test.coord,Vector.angular,line,Finset.sum_const_zero,add_zero]

lemma Layer.one (H : Layer N K M B s r ν lam p)
    (hK : Choice.IsSparse N K s u) (hz : |z d| ≤ 1/2)
    {v : Fin (m+1) → Fin n} {h : Rows (m+1)} {J : Edge N → Finset (Fin (m+1))}
    (f : Fits (N*s) r u v h) (hR : Reserve s ν lam u a F v B J) :
    Controlled z (N*s) r h (1-price M 1 p F z d) := by
  have hc := hR.choice f (NeZero.pos N) H.side H.rad H.small hK H.cube
  obtain ⟨μ,hμ,h1⟩ := H.law m h (a ∘ v) J hc
  have hl : IsFlagLaw p F μ :=
    ⟨hμ,fun S hS => h1.1 S fun e he => hR.full H.pos e (hS _ he)⟩
  have hw : price M 1 p F z d ≤ ∫ k, Vector.charge M 1 z d k ∂μ :=
    PieceBounds.worstMean_le (fun m => (Vector.charge_bounds hz M 1 m).1) hl
  rw [← Nat.mul_one M] at h1
  suffices hP : Paid (Orbit (N*s)) (exclusionDensity (N*s) r h) (line z (N*s))
      (price M 1 p F z d) from
    hP.damp (f.laws.density _ _) (line_meas _ _) (price_nn H.rare hz M 1 F)
  intro g hg hgi
  have ht := h1.2.1 (Vector.angular M 1 z d hz) g hg
    (fun y σ w => hgi y _ ⟨σ,w,rfl⟩)
  simp only [angular_score] at ht
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _) ht

lemma neutral (hh : Laws h) (z : Space) (L r : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    Controlled z L r h c := by
  have hP : Paid (Orbit L) (exclusionDensity L r h) (line z L) 0 := by
    intro g _ _;simp
  have h1 := hP.damp (hh.density _ _) (line_meas _ _) le_rfl
  intro g hg
  exact (h1 g hg).trans (mul_le_mul_of_nonneg_right (by simpa using hc)
    (integral_nonneg (hh.density _ _).weight.nn))

end Bulk.Batch
