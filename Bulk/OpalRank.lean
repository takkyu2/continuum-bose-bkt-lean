module

public import Bulk.OpalFinite
public import Bulk.OpalShort
public import Bulk.RanksPhysical

/-! # Transfer from simultaneous membership events to a complete conditional ranked sequence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]
open PD

lemma compare (hr : Ready v L T n w η) {F G B : Perm (Fin (n+1)) → ℝ}
    (h : ∀ π, |F π - G π| ≤ B π) :
    |meanOn v L T {w} F - meanOn v L T {w} G| ≤ meanOn v L T {w} B := by
  have h₁ := mean_mono hr.rep hr.side hr.temp hr.sector (F:=F) (G:=fun π => B π + G π)
    fun π => sub_le_iff_le_add.mp (abs_le.mp (h π)).2
  have h₂ := mean_mono hr.rep hr.side hr.temp hr.sector (F:=G) (G:=fun π => B π + F π)
    fun π => by linarith [(abs_le.mp (h π)).1]
  rw [mean_add] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma approximate (hr : Ready v L T n w η) (he : 0 < η) (hd : 0 < δ) (hd' : 3*δ ≤ 1)
    (herr : 48*η ≤ 2*δ^2*δ) [NeZero k] (hk : (k:ℝ)⁻¹ ≤ δ^3)
    {F : (ℕ → ℝ) → ℝ} (hF : PD.Test F 1) :
    |meanOn v L T {w} (n:=n+1) (fun π => F (ranked π)) -
      sample v L T n w (PD.read F (Fin k))| ≤ 7*δ := by
  have ha := compare hr (F:=fun π => F (ranked π))
    (G:=Ewens.expectation (Ewens.flat _) (PD.read F (Fin k)))
    (B:=fun π => δ + 2 * short (orbit π) δ) (empirical_test (Fin k) hF hd (by simpa using hk))
  rw [mean_add,mean_const hr.sector,mean_scale] at ha
  refine ha.trans ?_
  linarith only [small hr he hd hd' herr]

theorem ranks (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (hH : 0 < H)
    (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ w : Wind, Central H (d*L/T) w → 0 < windProb v L T (n+1) w ∧
      ∀ F, PD.Test F 1 → |cond v L T w (n:=n+1) (fun π => F (ranked π)) - pdOne F| ≤ ε := by
  let δ := min (1/3) (ε/9)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨k,hk,hs,hp⟩ := choose_size hd
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨b,hb,hf⟩ := Opal.finite (Fin k) hd
  let η := min b (δ^3/24)
  have hη : 0 < η := by unfold η;positivity
  have herr : 48*η ≤ 2*δ^2*δ := by linarith only [show η ≤ δ^3/24 from min_le_right _ _]
  have hd' : 3*δ ≤ 1 := by linarith only [show δ ≤ 1/3 from min_le_left _ _]
  obtain ⟨D,hD,h⟩ := ready hv hi hA hH hη
  refine ⟨D,hD,fun d T hd₀ hd₁ ht ht' => ?_⟩
  obtain ⟨P,hP,hq⟩ := h d T hd₀ hd₁ ht ht'
  refine ⟨P,hP,fun L n hl hn hn' w hw => ?_⟩
  have hr := hq L n hl hn hn' w hw
  refine ⟨by rw [← Agate.point];exact hr.sector,fun F hF => ?_⟩
  have ha := approximate hr hη hd hd' herr hs hF
  have hu := hf (relax hr (min_le_left _ _)) _ (hF.bounded _)
  rw [read_uniform] at hu
  rw [← Agate.single]
  refine (abs_sub_le _ _ _).trans ((add_le_add ha ((abs_sub_le _ _ _).trans
    (add_le_add hu (hp F hF)))).trans ?_)
  linarith only [show δ ≤ ε/9 from min_le_right _ _]

end Bulk.Opal
