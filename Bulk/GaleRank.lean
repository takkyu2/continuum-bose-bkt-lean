module

public import Bulk.GaleJoint
public import Bulk.RanksPhysical

/-! # A uniform comparison of ranked lengths at an observed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gale
open Wire Classical Finset Function Ewens Half.Flux
open scoped ENNReal

variable {J : Type} [Fintype J] [DecidableEq J] {n k : ℕ}
    {v : Space → ℝ≥0∞} {L T d A ε c η M δ : ℝ}

open BoseGas2D.Gas (orbit)
open PD

lemma mean_bound {F H : Half.Flux.Test n} {B : Perm (Fin n) → ℝ}
    (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (hF : Limited F) (hH : Limited H)
    (h : ∀ w π, |F w π - H w π| ≤ B π) :
    |mean v L T F - mean v L T H| ≤ boseMean v L T n (fun π _ => B π) := by
  have h₁ := Half.Flux.mono hv hl ht hF (hH.add (limited_const B))
    (fun w π => sub_le_iff_le_add'.mp (abs_le.mp (h w π)).2)
  have h₂ := Half.Flux.mono hv hl ht hH (hF.add (limited_const B))
    (fun w π => by linarith [(abs_le.mp (h w π)).1])
  rw [Half.Flux.add hv hl ht hH (limited_const B)] at h₁
  rw [Half.Flux.add hv hl ht hF (limited_const B)] at h₂
  change _ ≤ mean v L T (fun _ => B)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {F : Wind → (ℕ → ℝ) → ℝ}

lemma transfer (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hF : ∀ w, PD.Test (F w) 1) [NeZero k] (hd : 0 < δ) (hk : (k:ℝ)⁻¹ ≤ δ^3) (n : ℕ) :
    |mean (n:=n+1) v L T (fun w π => F w (ranked π)) -
      mean v L T (sample (fun w => read (F w) (Fin k)) n)| ≤
      δ + 2 * boseMean v L T (n+1) (fun π _ => short (orbit π) δ) := by
  let B (π : Perm (Fin (n+1))) := δ + 2 * short (orbit π) δ
  have h : Limited (n:=n+1) (fun w π => F w (ranked π)) :=
    limited_unit fun w π => (hF w).value (cell_mass (orbit π)).sorted
  have h₁ := mean_bound (B:=B) hv hl ht h (sample_bounded (fun w => (hF w).bounded (Fin k)) n)
    fun w π => empirical_test (Fin k) (hF w) hd (by simpa only [Fintype.card_fin] using hk) π
  simpa only [B,Tag.add,Tag.scale,Tag.mean_const hv hl ht] using h₁

lemma compare_pd (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hF : ∀ w, PD.Test (F w) 1) (hd : 0 < δ)
    (h : ∀ w, |uniform k (F w) - pdOne (F w)| ≤ δ) (n : ℕ) :
    |mean (n:=n) v L T (fun w _ => uniform k (F w)) -
      mean (n:=n) v L T (fun w _ => pdOne (F w))| ≤ δ := by
  have hm (w) : 0 ≤ uniform k (F w) ∧ uniform k (F w) ≤ 1 := by
    rw [← read_uniform]
    exact ref_mem ((hF w).bounded _)
  have hh : Limited (n:=n) (fun w _ => pdOne (F w)) := by
    refine fun π => ⟨1+δ,by positivity,fun w => abs_le.mpr ?_⟩
    have h₁ := abs_le.mp (h w)
    constructor <;> linarith [hm w]
  have h₁ := mean_bound (B:=fun _ => δ) hv hl ht (limited_unit fun w _ => hm w) hh (fun w _ => h w)
  rwa [Tag.mean_const hv hl ht] at h₁

end Bulk.Gale
