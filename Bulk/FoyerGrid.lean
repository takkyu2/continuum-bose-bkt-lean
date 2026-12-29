module

public import Bulk.FoyerSector

/-! # The total open mass over marked strings bounds the pair score -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
variable [NeZero g] {p₀ : ℝ}
open Atrium
variable {κ₀ : ℝ}


def openGrid (v : Space → ℝ≥0∞) (L h : ℝ) (l n j k : ℕ) (W : Finset (Fin n)) :=
  (n ! : ℝ≥0∞)⁻¹ * sumAll L (fun π (P : Paths n j) =>
    ∑ i ∈ W, Portal.broken v L h l π P (path π i k))

lemma partition (hv : Measurable v) (L h r s H b D : ℝ) (l k : ℕ) (W : Finset (Fin n)) :
    (∑ G, sumAll L (Portal.joint (j:=j) v L h r s H b D l k W G)) ≤
      sumAll L (fun π (P : Paths n j) => ∑ i ∈ W, Portal.broken v L h l π P (path π i k)) := by
  unfold sumAll
  rw [sum_comm]
  refine sum_le_sum fun π _ => ?_
  rw [← lintegral_finsetSum _ (fun G _ => Portal.joint_meas hv L h r s H b D l k W G π)]
  exact lintegral_mono fun P => Portal.charges hv L h r s H b D l k W π P

lemma scale {x y y' z a b c d : ℝ≥0∞} (h : x * a ≤ 2*(b*y + c*z)) (hy : y ≤ y') :
    d*x*a ≤ 2*(b*(d*y') + c*(d*z)) := by
  rw [mul_assoc]
  refine (mul_le_mul_right h d).trans ?_
  rw [mul_left_comm d 2,mul_add,mul_left_comm d b,mul_left_comm d c]
  exact mul_le_mul_right (add_le_add_left (mul_le_mul_right (mul_le_mul_right hy _) _) _) _

lemma comparison (F : Loose ha v C R L h r s A H (b/3) q (Arcade.limit D)) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 0 < r) (hl : r ≤ L) (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) (W : Finset (Fin n)) :
    Anchor.grid v L h l n j (test g p η κ₀ L h B r u H b D P₀ c k W) * Atrium.volume B ≤
      2 * (ENNReal.ofReal Atrium.count * openGrid v L h l n j k W +
        charge g n k j h H (b/3) * Anchor.grid v L h l n j (fun _ _ => 1)) := by
  have h₁ := Side.partition (j:=j) F.meas L F.step r s H b D l k W
    (fun π => test_meas g p η κ₀ L h B r u H b D P₀ c k W π)
  have h₂ := Side.partition (j:=j) F.meas L F.step r s H b D l k W (F:=fun _ _ => 1)
    (fun _ => measurable_const)
  unfold Law at h₁ h₂
  rw [Anchor.grid,Anchor.grid,← h₁,← h₂,openGrid]
  simp only [one_mul]
  refine scale ?_ (partition F.meas L h r s H b D l k W)
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun G _ => sector F l hG ht hr hl hu hH hD hm hκ W G

end Bulk.Foyer
