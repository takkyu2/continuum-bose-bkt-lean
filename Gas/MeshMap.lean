module

public import Gas.SeamLower
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.UnfoldGrid

/-! # Exchangeability at the intermediate cut, including its trajectory cost -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Cut Unfold Planar

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n k : ℕ}

def penalty (k : ℕ) [NeZero k] (u B : ℝ) (i : ι) (π : Perm ι) (A Y : ι → Plane) :=
  ENNReal.ofReal (expense B π (boxes k u A) (boxes k u Y) i)

theorem penalty_meas [NeZero k] (u B : ℝ) (i : ι) (π : Perm ι) :
    Measurable (Function.uncurry (penalty k u B i π)) :=
  boxes_meas u (fun A Y => ENNReal.ofReal (expense B π A Y i))

theorem penalty_map (k : ℕ) [NeZero k] (u B : ℝ) (e : ι ≃ κ) (i : ι) (π : Perm ι)
    (A Y : κ → Plane) :
    penalty k u B (e i) (e.permCongr π) A Y = penalty k u B i π (A ∘ e) (Y ∘ e) := by
  simp only [penalty,expense,size,Tag.relabel,sum_map,card_map,stepCount,
    Equiv.coe_toEmbedding,boxes,permCongr_apply,Equiv.symm_apply_apply,Function.comp_apply]

namespace Mesh
variable (t : Mesh)

theorem grid_map (e : ι ≃ κ) (l : ℕ) (A Y : κ → Plane) :
    ENNReal.ofReal (gridKernel (energy t.v t.L t.m) t.step l A Y) =
      ENNReal.ofReal (gridKernel (energy t.v t.L t.m) t.step l (A ∘ e) (Y ∘ e)) := by
  have he (X Z : κ → Plane) : freeKernel t.step (X ∘ e) (Z ∘ e) = freeKernel t.step X Z :=
    e.prod_comp (fun i => heat t.step (Z i - X i))
  have h0 (X Z : κ → Plane) : gridKernel (energy t.v t.L t.m) t.step 0 X Z =
      gridKernel (energy t.v t.L t.m) t.step 0 (X ∘ e) (Z ∘ e) := by
    rw [gridKernel,gridKernel,he,FieldBound.energy_comp_equiv]
  induction l generalizing A with
  | zero => rw [h0]
  | succ l ih =>
    rw [ofReal_gridKernel_succ' (measurable_energy t.hv _ _) (energy_nonneg _ _ _) t.pos,
      ofReal_gridKernel_succ' (measurable_energy t.hv _ _) (energy_nonneg _ _ _) t.pos,
      volume_pi,volume_pi,← lintegral_comp_relabel e]
    exact lintegral_congr fun X => by rw [h0 A X,ih X]

theorem raw_map (e : ι ≃ κ) (π : Perm ι)
    {H : (ι → Plane) → (ι → Plane) → ℝ≥0∞} {G : (κ → Plane) → (κ → Plane) → ℝ≥0∞}
    (h : ∀ A Y, G A Y = H (A ∘ e) (Y ∘ e)) :
    t.raw (e.permCongr π) G = t.raw π H := by
  unfold raw
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2 → ℤ))).tsum_eq]
  refine tsum_congr fun w => ?_
  rw [← lintegral_comp_relabel e]
  refine lintegral_congr fun A => ?_
  rw [volume_pi,volume_pi,← lintegral_comp_relabel e]
  refine lintegral_congr fun Y => ?_
  have he : (t.endAt (e.permCongr π) w A) ∘ e = t.endAt π (w ∘ e) (A ∘ e) := by
    ext i
    simp [endAt,permCongr_apply]
  unfold density arm
  rw [t.grid_map e _ A Y,t.grid_map e _ Y,h,he]
  rfl

theorem permute (k : ℕ) [NeZero k] (u B : ℝ) (e : ι ≃ κ) (i : ι) (π : Perm ι) :
    t.raw (e.permCongr π) (penalty k u B (e i) (e.permCongr π)) =
      t.raw π (penalty k u B i π) :=
  t.raw_map e π (penalty_map k u B e i π)

theorem penalty_same (k : ℕ) [NeZero k] (u B : ℝ) (i : Fin (n+1)) :
    t.total (n+1) (penalty k u B i) = t.total (n+1) (penalty k u B 0) := by
  unfold total
  rw [← Equiv.sum_comp (swap 0 i).permCongr]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  simpa only [swap_apply_left] using t.permute k u B (swap 0 i) 0 π

theorem sort_penalty (k : ℕ) [NeZero k] (u B : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℝ≥0∞) * t.total (n+1) (penalty k u B 0) =
      ∑ j ∈ range (n+1), ((n-j)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-j)),
        t.raw (sumCongr (finRotate (j+1)) σ)
          (penalty k u B (Sum.inl 0) (sumCongr (finRotate (j+1)) σ)) :=
  Tag.sort (fun _ _ _ i π => t.raw π (penalty k u B i π))
    (fun _ _ _ _ _ _ e i π => t.permute k u B e i π) n

end Mesh
end BoseGas2D.Gas.Seam
