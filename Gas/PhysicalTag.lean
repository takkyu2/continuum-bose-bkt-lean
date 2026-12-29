module

public import Gas.Balance

/-! # A lower bound for the truncated physical tag on any prescribed set of scales -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Planar

variable {s d n m j M : ℕ} {ρ L T B p q D : ℝ}

theorem at_grid
    (hρ : 0 < ρ) (hT : 0 < T) (hN : (n+1 : ℝ) ≤ 2*ρ*L^2)
    (hmask : MaskGain M p q) (hB : 1 ≤ B) (hb : cost T B * Disk.insertionCost ρ T 2 ≤ 1/2)
    (h : GridLower.Available (disk ρ) ρ L T m j n M 1 2 p q 1 D)
    (hs : 1 ≤ s) (hl : 8*Planar.scale (s-1) < d) (hd : 2*d*D ≤ L) :
    Tag.z (disk ρ) L T m j (n := n+1) (fun _ => unit D * √s) ≤
      Tag.z (disk ρ) L T m j (n := n+1) (fun π => bill ρ T B (capped d (orbit π 0).card)) := by
  obtain ⟨k,inst,u,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hu,hD,_,_,_,_,_,_,hj,w,hw,hrare⟩ := h
  have hu0 := one_pos.trans_le hu
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hd' : d ≤ k/2 := by
    have hdk : (2:ℝ)*d ≤ k :=
      le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (2:ℝ)*d)).trans hd) hu0
    have : 2*d ≤ k := by exact_mod_cast hdk
    omega
  rw [Nat.mul_one] at hw
  let t' : Mesh := ⟨disk ρ,k*u,T,m,j,j'+1,Disk.measurable_disk ρ,by positivity,hT,by omega,by omega⟩
  rw [Tag.z_const (Disk.measurable_disk ρ) hT]
  have hN' : ((n+1 : ℕ) : ℝ) ≤ 2*ρ*(k*u)^2 := by push_cast; exact hN
  exact balance t' rfl hu hD hk hρ rfl hN' hB hb hd' hs
    (grid (Disk.repulsive hρ) hu hT hj hmask hk hw hrare hs hl hd')

def avg (ρ L T : ℝ) (n : ℕ) (R : ℝ) := tagMean ρ L T n (fun i => min (i:ℝ) R)

theorem avg_pos (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ avg ρ L T n R := by
  rw [← Tag.mean_const hρ hL hT (n+1) 1]
  exact Tag.mono hρ hL hT fun π =>
    le_min (by exact_mod_cast (Tag.size π 0).1) hR

theorem avg_mono (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) {R S : ℝ} (h : R ≤ S) :
    avg ρ L T n R ≤ avg ρ L T n S :=
  Tag.mono hρ hL hT fun _ => min_le_min_left _ h

theorem physical_bill (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n d : ℕ) (B : ℝ) :
    boseMean ρ L T (n+1) (fun π _ => bill ρ T B (capped d (orbit π 0).card)) =
      bill ρ T B (avg ρ L T n d) := by
  unfold bill
  rw [Tag.add,Tag.scale,Tag.scale,Tag.mean_const hρ hL hT]
  rfl

theorem scales (Θ : ℝ) :
    ∃ ρ₀ D : ℝ, 1 ≤ ρ₀ ∧ 0 < D ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ c : ℝ, 0 < L₀ ∧ 0 < c ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
          ∀ s d : ℕ, 1 ≤ s → 8*Planar.scale (s-1) < d → 2*d*D ≤ L →
            c * √s ≤ avg ρ L T n d := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨M,p,q,hM,hp,hp1,hq,hmask⟩ := mask_gain
  obtain ⟨D,ξ,hD,hξ,h⟩ := exists_cut hM hp hp1 hq (by norm_num : (0:ℝ)<1)
  refine ⟨1+1/ξ,D,le_add_of_nonneg_right (by positivity),hD,fun ρ hρ₀ T ht => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hξ' : ((1:ℕ):ℝ)/ρ < ξ := by
    rw [Nat.cast_one,div_lt_iff₀ hρ,mul_comm,← div_lt_iff₀ hξ]
    linarith
  have hT := ht.1
  obtain ⟨B,hB,hb⟩ := choose_speed hρ hT
  have hu := unit_pos hD
  have hv : 0 < bill ρ T B 1 := by unfold bill; positivity
  obtain ⟨L₀,hL₀,hc⟩ := h 1 le_rfl ρ T hρ hξ' (low_of_le hT ht.2) 2
  refine ⟨L₀,unit D / bill ρ T B 1,hL₀,by positivity,fun n L hL hn hN s d hs hl hd => ?_⟩
  have hL' := hL₀.trans_le hL
  have he : unit D * √s ≤ bill ρ T B (avg ρ L T n d) := by
    rw [← physical_bill hρ1 hL' hT,← Tag.mean_const hρ1 hL' hT (n+1) (unit D * √s)]
    refine Tag.compare hρ1 hL' hT (fun _ => by positivity)
      (fun _ => bill_nonneg hρ hT _ _ _) fun m hm => ?_
    obtain ⟨p₀,hp₀⟩ := hc L m n hL hm hn hN
    exact ⟨p₀,fun P hP => at_grid hρ hT hN hmask hB hb (hp₀ P hP) hs hl hd⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hv]
  refine he.trans ?_
  have ha := avg_pos hρ1 hL' hT n (show 1 ≤ (d:ℝ) by exact_mod_cast (by omega : 1 ≤ d))
  unfold bill
  nlinarith [mul_le_mul_of_nonneg_right ha hT.le]

end BoseGas2D.Gas.Seam
