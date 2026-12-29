module

public import Bulk.ThermalLinear
public import Bulk.Cycles
public import Gas.TagNormal

/-! # Density-independent moments and exponential decay at unit temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {r t d L : ℝ}

open BoseGas2D.Gas.Tag (exp_series)

def size (n : ℕ) (L : ℝ) := ((n+1:ℕ):ℝ) / L^3

theorem size_pos (n : ℕ) (hL : 0 < L) : 0 < size n L := by unfold size;positivity

theorem size_mul (n : ℕ) (hL : 0 < L) : size n L * L^3 = ((n+1:ℕ):ℝ) :=
  div_mul_cancel₀ _ (by positivity)

def returns (D c : ℝ) := Tag.prefactor 1 * (D * (1 - Real.exp (-c/2))⁻¹)

lemma returns_pos {D c : ℝ} (hD : 0 < D) (hc : 0 < c) : 0 < returns D c := by
  have he : 0 < 1 - Real.exp (-c/2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp := Tag.prefactor_pos one_pos
  unfold returns
  positivity

theorem moment (hv : IsRepulsive v) (hL : 1 ≤ L) (n : ℕ) {D c : ℝ}
    (hD : 0 < D) (hc : 0 < c) (h : positiveRatio v (size n L) D c) :
    tagMean v L 1 n (fun k => Real.exp (c/2*k)) ≤ returns D c := by
  have hl := one_pos.trans_le hL
  have ht := size_pos n hl
  have hn := size_mul n hl
  have hL' : max 1 (Real.sqrt (1/1)) ≤ L := by simpa using hL
  have hp := Tag.prefactor_pos one_pos
  refine Tag.by_series hv hL' one_pos (a := fun k => D * size n L * Real.exp (-c*k))
    (fun _ => by positivity) (fun _ => by positivity)
    (fun m j => h L hL m j _ hn.ge) (returns_pos hD hc).le ?_
  refine (mul_le_mul_of_nonneg_left (exp_series hc (mul_pos hD ht) n)
    (by positivity : 0 ≤ L^3 * Tag.prefactor 1)).trans_eq ?_
  unfold returns
  rw [← hn]
  ring

theorem estimates (hr : 0 < r) (h : r < critical) :
    ∃ δ C c B b : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < b ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v → ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      size n L ≤ r → size n L * strength v ^ 3 ≤ δ →
      superfluidFraction v L 1 (n+1) ≤ C * size n L * Real.exp (-c*L) ∧
      (∀ x z, (densityMatrix v L 1 n x (x+z)).re ≤ C * size n L *
        Real.exp (-c * torusNorm L z)) ∧
      tagMean v L 1 n (fun k => Real.exp (b*k)) ≤ B := by
  obtain ⟨δ,D,d,hδ,hD,hd,hm⟩ := linear hr h
  obtain ⟨A,a,hA,ha,hh⟩ := high_linear one_pos hd
  refine ⟨δ,D*A,a,returns D d,d/2,hδ,by positivity,ha,returns_pos hD hd,
    by positivity,fun v hv n L hL ht htv => ?_⟩
  have hl := one_pos.trans_le hL
  have hs := size_pos n hl
  have hq := hm v hv _ hs ht htv
  obtain ⟨_,_,hw,hγ⟩ := hh v hv _ (mul_pos hD hs) n L hL
    (fun m j => hq L hL m j _ (size_mul n hl).ge)
  rw [mul_right_comm D A]
  exact ⟨hw,fun x z => (hγ x z).2.2,moment hv hL n hD hd hq⟩

end Bulk.Normal
