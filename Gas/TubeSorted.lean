module

public import Gas.TubeSector
import BoseGas2D.Gas.Unfold
import Gas.TagSorted

/-! # The exact canonical sum with two marks, a length and a total winding -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath Limit

variable {j k n : ℕ} {ρ L h T : ℝ}

theorem sector_grid (ρ L T : ℝ) (j : ℕ) (H : W → ℝ≥0∞) (π : Perm (Fin n)) :
    sector ρ L (1/T/(j+1)) j H π =
      ∑' u, (∫⁻ w, Record.links ρ L T j π u w ∂Measure.pi fun _ => planeLegs L j)
        * H (∑ i, u i) := by
  have hm (u : Fin n → W) : Measurable (Record.links ρ L T j π u) :=
    (measurable_prod_liftKernel L _ j n π u).mul
      (measurable_expPairSum (measurable_disk ρ) L _ 1 j n)
  have he (v : Paths j n) :
      total L (1/T/(j+1)) H π v * boltz (E ρ L (1/T/(j+1)) 1) v =
      ∑' u, Record.links ρ L T j π u v * H (∑ i, u i) := by
    rw [total, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun _ => mul_right_comm _ _ _
  simp_rw [sector,he]
  rw [lintegral_tsum (fun u => ((hm u).mul_const _).aemeasurable)]
  exact tsum_congr fun u => lintegral_mul_const _ (hm u)

def block (ρ L h : ℝ) (j k n : ℕ) (H : W → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin n), sector ρ L h j H (sumCongr (finRotate k) σ)

theorem sector_sort (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (j : ℕ)
    (f : ℕ → ℝ≥0∞) (H : W → ℝ≥0∞) {F : Record.Obs (n+1)}
    (hf : Record.UnitBound F)
    (he : ∀ π u, ENNReal.ofReal (F π u) = f (orbit π 0).card * H (∑ i, u i)) :
    ((n+1:ℕ) : ℝ≥0∞) * ENNReal.ofReal (Record.score L (Tag.grid ρ L T j (n+1)) F) =
      ∑ l ∈ Finset.range (n+1), f (l+1) * block ρ L (1/T/(j+1)) j (l+1) (n-l) H := by
  let h := 1/T/((j:ℝ)+1)
  let G := fun (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Perm ι) =>
    f (orbit π a).card * sector ρ L h j H π
  have hg : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (e : ι ≃ κ) (a : ι) (π : Perm ι), G κ (e a) (e.permCongr π) = G ι a π := by
    intro ι κ _ _ _ _ e a π
    unfold G
    rw [Tag.relabel,Finset.card_map,map_sector]
  have heq (π : Perm (Fin (n+1))) :
      (∑' u, (∫⁻ w, Record.links ρ L T j π u w ∂Measure.pi fun _ => planeLegs L j)
        * ENNReal.ofReal (F π u)) = G (Fin (n+1)) 0 π := by
    unfold G h
    rw [sector_grid, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun u => by rw [he,mul_left_comm]
  rw [← Record.grid_score ρ hL hT j hf]
  simp_rw [heq]
  refine (Tag.sort G hg n).trans (Finset.sum_congr rfl fun l _ => ?_)
  unfold G
  simp_rw [Tag.card_block,← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem score_pick (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (j : ℕ)
    (f : ℕ → ℝ≥0∞) (H : W → ℝ≥0∞) {F : Record.Obs (n+1)}
    (hf : Record.UnitBound F)
    (he : ∀ π u, ENNReal.ofReal (F π u) = f (orbit π 0).card * H (∑ i, u i))
    (hk : k ≤ n) (hfk : f (k+1) = 1) :
    block ρ L (1/T/(j+1)) j (k+1) (n-k) H ≤
      ((n+1:ℕ) : ℝ≥0∞) * ENNReal.ofReal (Record.score L (Tag.grid ρ L T j (n+1)) F) := by
  rw [sector_sort ρ hL hT j f H hf he]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [hfk,one_mul]

end BoseGas2D.Gas.Tube
