module

public import Bulk.SideSector

/-! # Recombining the maximal sets in the original canonical integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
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


lemma total_mass (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (r s H b D : ℝ)
    (l k : ℕ) (W : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :
    (∑ G, parcel v L h r s H b D l k W G π P) = Harbor.full v L h l π P := by
  obtain ⟨G,hg,hu⟩ := peak L hh r s H b D k W π P
  rw [sum_eq_single_of_mem G (mem_univ _) (f:=fun G => parcel v L h r s H b D l k W G π P)
    (fun I _ hi => ite_eq_right (fun he => hi (hu I he)))]
  exact ite_eq_left hg

lemma partition (hv : Measurable v) (L : ℝ) (hh : 0 < h) (r s H b D : ℝ)
    (l k : ℕ) (W : Finset (Fin n)) {F : Perm (Fin n) → Paths n j → ℝ≥0∞}
    (hf : ∀ π, Measurable (F π)) :
    (∑ G, sumAll L (fun π P => F π P * parcel v L h r s H b D l k W G π P)) =
      ∫⁻ P, ∑ π, F π P * Harbor.full v L h l π P ∂Law L n j := by
  unfold sumAll
  have hm (π : Perm (Fin n)) : Measurable (fun P => F π P * Harbor.full v L h l π P) :=
    (hf π).mul (Harbor.full_meas hv L h l j π)
  rw [sum_comm,lintegral_finsetSum _ fun π _ => hm π]
  refine sum_congr rfl fun π _ => ?_
  have hg (G : Finset (Fin n)) : Measurable (fun P => F π P * parcel v L h r s H b D l k W G π P) :=
    (hf π).mul (parcel_meas hv L h r s H b D l k W G π)
  rw [← lintegral_finsetSum _ (fun G _ => hg G)]
  refine lintegral_congr fun P => ?_
  rw [← mul_sum,total_mass v L hh]

theorem integrated [Nonempty (Fin n)] (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε) (hp : 0 ≤ ε)
    (hs : Sites L B (s*√(duration h a)) (region g f) O)
    (ht' : u ≤ s*√(duration h a)) (hu : u ≤ B) (hq : fine c q ≤ 1)
    (W : Finset (Fin n)) :
    Anchor.grid v L h l n j (fun _ _ => 1) * wanted g p f ≤
      Anchor.grid v L h l n j (payment L h B r u H b D c k g p f ε (fine c q) W O) := by
  have h₁ := partition (j:=j) F.meas L F.step r s H b D l k W (F:=fun _ _ => 1)
    (fun _ => measurable_const)
  have h₂ := partition (j:=j) F.meas L F.step r s H b D l k W
    (fun π => payment_meas L h B r u H b D c k g p f ε (fine c q) W O π)
  unfold Law at h₁ h₂
  rw [Anchor.grid,Anchor.grid,← h₁,← h₂,mul_assoc,sum_mul]
  simp only [one_mul]
  exact mul_le_mul_right (sum_le_sum fun G _ => sector F l hh ht hp hs ht' hu hq W G) _

end Bulk.Side
