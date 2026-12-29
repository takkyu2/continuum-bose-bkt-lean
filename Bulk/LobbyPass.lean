module

public import Bulk.LobbyOccupation

/-! # Removing the partition function after the open and closed mesh limits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {i : Fin n} {A₀ : Vec Space n → Vec Space n → ℝ≥0∞}


lemma cancel {a b c d u w x : ℝ≥0∞} (hx : x ≠ 0) (hx' : x ≠ ∞)
    (he : a*x*b ≤ 2*(c*(d*(u*x))+w*x)) : a*b ≤ 2*(c*d*u + w) := by
  rw [← ENNReal.mul_le_mul_iff_left hx hx',mul_assoc 2,add_mul,mul_right_comm a]
  simpa only [mul_assoc] using he

lemma pass (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {a b c d w : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (hd : d ≠ ∞) (hw : w ≠ ∞)
    (he : ∀ᶠ j in atTop,
      let Z := sample hv hL T (n+1) j (fun _ _ => 1)
      a * Z * b ≤ 2 * (c*(d * Foyer.opened v L (Porch.tick T j) (cutoff hv hL) (n+1) j) +
        w * Z)) :
    a*b ≤ 2 * (c*d*(Surf.V L * ENNReal.ofReal (spatialMoment v L T n 0)) + w) := by
  have hz := Quay.unit hv hL hT (n+1)
  have ho := limit hv hL hT (n+1)
  rw [occupation hv hL hT] at ho
  have h₁ := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hz (Or.inr ha)) (Or.inr hb)
  simp only [mul_comm b] at h₁
  have h₂ := ENNReal.Tendsto.const_mul
    ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ho (Or.inr hd))
      (Or.inr hc)).add (ENNReal.Tendsto.const_mul hz (Or.inr hw))) (Or.inr
      (show (2:ℝ≥0∞) ≠ ∞ by finiteness))
  have hu := le_of_tendsto_of_tendsto h₁ h₂ he
  rw [← mul_assoc (Surf.V L)] at hu
  exact cancel (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT _)).ne'
    ENNReal.ofReal_ne_top hu

end Bulk.Lobby
