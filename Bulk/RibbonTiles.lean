module

public import Bulk.RibbonBins
public import Bulk.RibbonShift
public import Bulk.HalfBins

/-! # A mesh-independent family of bins on the last point of each marked leg -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped ENNReal NNReal
open Half

variable {L η r c : ℝ} {v : Space → ℝ≥0∞} {j k : ℕ}

def width (η : ℝ) (k : ℕ) := η * Real.sqrt k / 2

lemma width_pos (hη : 0 < η) (hk : 0 < k) : 0 < width η k := by
  unfold width; positivity

def tiles (L r : ℝ) (j : ℕ) (a : Palette L r) :=
  (fun x : Leg j => x (Fin.last j)) ⁻¹' bins L r a

lemma tiles_nonempty (hL : 0 < L) (hr : 0 < r) : Nonempty (Palette L r) :=
  ⟨fun _ => ⟨0,Nat.ceil_pos.mpr (div_pos hL hr)⟩⟩

lemma tiles_cover (L : ℝ) (hr : 0 < r) (j : ℕ) :
    ∀ᵐ x ∂normalize (cellLegs L j), ∃! a, x ∈ tiles L r j a := by
  obtain ⟨C,hC,he,h⟩ := (bins_part hr L).law
  have hm : ∀ᵐ x ∂box L, x ∈ C := by
    nth_rw 1 [← he]
    exact ae_restrict_mem hC
  have ht : ∀ᵐ x ∂cellLegs L j, x (Fin.last j) ∈ C :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+1) => box L) (Fin.last j)).ae hm
  exact Measure.ae_smul_measure (ht.mono fun x hx => h _ hx) _

lemma heat_bins (hv : Measurable v) (hL : 0 < L) (hη : 0 < η) (hk : 0 < k)
    (h₁ : cost η ≤ c) (h₂ : cost η ^ 2 ≤ c) (m j : ℕ) :
    Bins (heatFlow hv hL m j) k (extra j k η) c (tiles L (width η k) j) where
  meas a := (measurable_pi_apply (Fin.last j)) ((bins_part (width_pos hη hk) L).meas a)
  cover := tiles_cover _ (width_pos hη hk) _
  near a x hx y hy := near_heat hv hL hη m h₁ h₂ x y (by
    have h := bins_small (width_pos hη hk) a _ hx _ hy
    rw [width] at h
    linarith)

end Bulk.Ribbon
