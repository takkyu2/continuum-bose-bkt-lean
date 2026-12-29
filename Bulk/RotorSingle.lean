module

public import Bulk.RotorFee
public import Bulk.RotorCompose

/-! # One group of labels pays the binomial test despite external spectators -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Set Classical RelayShift Batch Bulk.Cubic
open scoped ENNReal

variable {m n k N K M B l : ℕ} {L r s ν lam p b : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}
  {a : Fin n → Fin 3 → ℤ} {F : Finset (Vertex N)} {J : Edge N → Finset (Fin k)}
  [NeZero N] {z : Space}

lemma single (H : Layer N K M B s r ν lam p)
    (hK : Choice.IsSparse N K s u) (hb : 0 ≤ b)
    (hz : Function.Injective (code z)) (hl : 1 ≤ l)
    {v : Fin (m+1) → Fin n} {h : Rows (m+1)} {J : Edge N → Finset (Fin (m+1))}
    (f : Fits (N*s) r u v h) (hR : Reserve s ν lam u a F v B J) :
    Gauge z l (N*s) r h (floorMass M l p b z F) := by
  have hc := hR.choice f (NeZero.pos N) H.side H.rad H.small hK H.cube
  obtain ⟨μ,hμ,h1⟩ := H.law m h (a ∘ v) J hc
  have ht : IsFlagLaw p F μ :=
    ⟨hμ,fun S hS => h1.1 S fun e he => hR.full H.pos e (hS _ he)⟩
  have hw : floorMass M l p b z F ≤ ∫ k, fee M l b z k ∂μ :=
    PieceBounds.worstMean_le (fee_pos hb M l _) ht
  suffices hP : Tax z l (Orbit (N*s)) (exclusionDensity (N*s) r h) (line z (N*s))
      (ENNReal.ofReal (floorMass M l p b z F) * ∫⁻ y, exclusionDensity (N*s) r h y) from
    hP.pass (mul_pos (by exact_mod_cast NeZero.pos N) H.side) hz hl (f.laws.density _ _) (floor_nn H.rare hb _ _ _ _)
  intro φ hφ g hg hgi
  have he := h1.2.1 (probe M hb hφ) g hg (fun y σ w => hgi y _ ⟨σ,w,rfl⟩)
  simp only [probe_score] at he
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _) he

end Bulk.Roll
