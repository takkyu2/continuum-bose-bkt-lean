module

public import Gas.TubeCarry
public import Gas.TubeCover

/-! # Uniform packing of the returning track up to the full particle number -/

@[expose] public section
noncomputable section

namespace BoseGas2D.Gas.Tube
open Disk Bath

variable {k : ℕ} {ρ L t : ℝ}

def tagCode (m : ℤ) (i : Fin (k+1)) (u : Fin (k+1) → W) (l : Fin (k+1)) :=
  (decide (l.val ≤ k+1-l.val), u l 1, u l 0-m*u l 1,
    (height i:ℤ)-height l+m*u l 0)

lemma code_inj (m : ℤ) (i : Fin (k+1)) (u : Fin (k+1) → W) :
    Function.Injective (tagCode m i u) := by
  intro a b h
  simp only [tagCode,Prod.mk.injEq] at h
  obtain ⟨he,h₁,h₀,ha⟩ := h
  rw [h₁] at h₀
  have hu : u a 0 = u b 0 := by omega
  rw [hu] at ha
  have hd : height a = height b := by omega
  unfold height at hd
  apply Fin.ext
  by_cases hab : a.val ≤ k+1-a.val
  · have hbb : b.val ≤ k+1-b.val := of_decide_eq_true (he.symm.trans (decide_eq_true hab))
    omega
  · have hbb : ¬b.val ≤ k+1-b.val := fun hb => hab
      (of_decide_eq_true (he.trans (decide_eq_true hb)))
    omega

def trackCount (ρ t : ℝ) := bound (6*reach t + 2*ρ)

lemma packed_track (hρ : 0 < ρ) (hL : 1 ≤ L) (ht : 0 < t)
    (hk : ((k+1:ℕ):ℝ) ≤ 2*ρ*L^2) (x : Plane) :
    Packed L t (trackCount ρ t) (track L (mesh L) x k) := by
  intro i
  let C := track L (mesh L) x k
  choose u hu using fun l : Fin (k+1) => Disk.exists_torusNorm_eq (one_pos.trans_le hL) (C i - C l)
  have hR := reach_pos ht
  obtain ⟨hl,hr⟩ := mesh_size hL
  refine code_bound _ (tagCode (mesh L) i u) ?_ (code_inj _ _ _)
  intro l h
  have hc : ‖C i-C l+period L (u l)‖ ≤ reach t := (hu l).ge.trans (Finset.mem_filter.mp h).2
  unfold C at hc
  rw [different] at hc
  have hd : |(((height i:ℤ)-height l : ℤ):ℝ)| ≤ 2*ρ*L^2 := by
    refine le_trans ?_ hk
    exact_mod_cast (by rw [abs_le]; unfold height; omega :
      |((height i:ℤ)-height l)| ≤ ((k+1:ℕ):ℤ))
  obtain ⟨h₁,h₂,h₃⟩ := carry hL hρ hR hl hr hd hc
  unfold tagCode
  refine code_mem _ ?_ ?_ ?_ <;> linarith

theorem returns (hρ : 0 < ρ) (hL : 1 ≤ L) (ht : 0 < t)
    (hk : ((k+1:ℕ):ℝ) ≤ 2*ρ*L^2) :
    Arrives L t (trackCount ρ t) k 0 := by
  intro x
  rw [Unfold.period_zero,add_zero]
  refine ⟨track L (mesh L) x k, start _ _ _ _, stride_step hL (mesh_size hL).1 x,
    stride_end hL (mesh_size hL).1 x k,packed_track hρ hL ht hk x⟩

end BoseGas2D.Gas.Tube
