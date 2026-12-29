module

public import Bulk.NearIdealStiffness
public import Bulk.ThermalNormal

/-! # Infinite-volume envelopes for the winding response -/

@[expose] public section
noncomputable section

namespace Bulk
open scoped ENNReal
open Filter Topology

def thermodynamic (ρ : ℝ) : Filter (ℝ × ℕ) :=
  comap Prod.fst atTop ⊓ comap (fun p => ((p.2+1:ℕ):ℝ)/p.1^3) (𝓝 ρ)

def helicityValues (v : Space → ℝ≥0∞) (T : ℝ) (p : ℝ × ℕ) : Set ℝ :=
  {y | ∃ z : Space, ‖z‖^2 = 1 ∧ y = T/p.1 * boseMean v p.1 T (p.2+1) (fun _ u => projected z u ^ 2)}

def lowerHelicity (v : Space → ℝ≥0∞) (ρ T : ℝ) :=
  liminf (fun p => sInf (helicityValues v T p)) (thermodynamic ρ)
def upperHelicity (v : Space → ℝ≥0∞) (ρ T : ℝ) :=
  limsup (fun p => sSup (helicityValues v T p)) (thermodynamic ρ)

def lowerBoundary (v : Space → ℝ≥0∞) (ρ : ℝ) :=
  sInf {T : ℝ | 0 < T ∧ lowerHelicity v ρ T = 0}
def upperBoundary (v : Space → ℝ≥0∞) (ρ : ℝ) :=
  sSup {T : ℝ | 0 < T ∧ 0 < upperHelicity v ρ T}

namespace NearIdeal

variable {ρ T : ℝ} {v : Space → ℝ≥0∞}

def density (p : ℝ × ℕ) := ((p.2+1:ℕ):ℝ)/p.1^3

lemma length_limit (ρ : ℝ) : Tendsto Prod.fst (thermodynamic ρ) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma density_limit (ρ : ℝ) : Tendsto density (thermodynamic ρ) (𝓝 ρ) :=
  tendsto_comap.mono_left inf_le_right

lemma boxes_exist (hρ : 0 < ρ) : (thermodynamic ρ).NeBot := by
  let w (L : ℝ) := (L,⌊ρ*L^3⌋₊)
  suffices h : Tendsto w atTop (thermodynamic ρ) from h.neBot
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,tendsto_comap_iff.mpr ?_⟩
  have ht : Tendsto (fun L : ℝ => ρ + 1/L^3) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x:=ρ)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)))
  change Tendsto (fun L : ℝ => ((⌊ρ*L^3⌋₊+1:ℕ):ℝ)/L^3) atTop (𝓝 ρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    rw [le_div_iff₀ (by positivity),Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma occupied (v : Space → ℝ≥0∞) (T : ℝ) (p : ℝ × ℕ) : (helicityValues v T p).Nonempty := by
  refine ⟨_,WithLp.toLp 2 ![1,0,0],?_,rfl⟩
  norm_num [Unfold.norm_sq_plane]

lemma nonnegative (hv : IsRepulsive v) (hT : 0 < T) {p : ℝ × ℕ} (hL : 0 < p.1) :
    ∀ y ∈ helicityValues v T p, 0 ≤ y ∧ y ≤ 2*density p := by
  rintro _ ⟨z,hz,rfl⟩
  rw [convention hv hL hT]
  have hu := Vector.upper hv hL hT (p.2+1) z
  rw [hz] at hu
  have hd : 0 ≤ 2*density p := by unfold density; positivity
  exact ⟨mul_nonneg hd hu.1,mul_le_of_le_one_right hd hu.2⟩

end NearIdeal
end Bulk
