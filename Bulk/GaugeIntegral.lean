module

public import Bulk.GaugeSlice

/-! # Integration of both sides over the same physical paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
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


lemma sector (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Terms p c s C A H q η ε) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (W G : Finset (Fin n)) :
    let M := parcel (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g obs η L h B r u H b D P₀ c k W
    sumAll L (fun τ P => J τ P * M τ P) ≤ sumAll L (fun τ P => pay obs L τ P * M τ P) := by
  intro M J
  have hz (π : Perm (Fin n)) (hn : ¬ G ⊆ starts π (k+1) W) (Q : Paths n j) :
      M π Q = 0 := ite_eq_right (fun he => hn he.1.sub)
  have hm' (π : Perm (Fin n)) : Measurable (M π) := parcel_meas F.meas ..
  have h₁ (π : Perm (Fin n)) : Measurable (J π) := test_meas ..
  rw [← mul_one (sumAll ..)]
  apply classes (G:=G) (W:=W) (k:=k)
  · intro π hn; simp only [hz π hn,mul_zero,lintegral_zero]
  · intro π hn; simp only [hz π hn,mul_zero,lintegral_zero]
  intro σ
  apply money ha L W G σ (fun π => (h₁ π).mul (hm' π)) (fun π => (pay_meas ..).mul (hm' π))
  intro z
  rw [mul_one]
  exact slice F l hG ht hr hu hm obs hj W z.1 z.2

theorem comparison (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Terms p c s C A H q η ε) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (W : Finset (Fin n)) :
    Anchor.grid v L h l n j (test g obs η L h B r u H b D P₀ c k W) ≤
      Anchor.grid v L h l n j (pay obs L) := by
  have h₁ := Side.partition (j:=j) F.meas L F.step r s H b D l k W
    (fun π => test_meas g obs η L h B r u H b D P₀ c k W π)
  have h₂ := Side.partition (j:=j) F.meas L F.step r s H b D l k W (fun π => pay_meas obs L π)
  unfold Law at h₁ h₂
  rw [Anchor.grid,Anchor.grid,← h₁,← h₂]
  exact mul_le_mul_right (sum_le_sum fun G _ => sector F l hG ht hr hu hm obs hj W G) _

end Bulk.Gauge
