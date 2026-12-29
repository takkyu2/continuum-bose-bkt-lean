module

public import Bulk.FoyerSlice

/-! # Integrating the exterior and summing classes of permutations -/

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


lemma sum_add (L : ℝ) (u v : ℝ≥0∞) {F R : Perm (Fin n) → Paths n j → ℝ≥0∞}
    (hf : ∀ π, Measurable (F π)) (hr : ∀ π, Measurable (R π)) :
    sumAll L (sumCost u v F R) = 2 * (u * sumAll L F + v * sumAll L R) := by
  unfold sumAll sumCost
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,lintegral_add_left ((hf π).const_mul u),
    lintegral_const_mul _ (hf π),lintegral_const_mul _ (hr π)]

lemma sector (F : Loose ha v C R L h r s A H (b/3) q (Arcade.limit D)) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 0 < r) (hl : r ≤ L) (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) (W G : Finset (Fin n)) :
    let M := Side.parcel (j:=j) v L h r s H b D l k W G
    let N := Portal.joint (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g p η κ₀ L h B r u H b D P₀ c k W
    sumAll L (fun τ P => J τ P * M τ P) * Atrium.volume B ≤
      2 * (ENNReal.ofReal Atrium.count * sumAll L N + charge g n k j h H (b/3) * sumAll L M) := by
  intro M N J
  have hz (π : Perm (Fin n)) (hn : ¬ G ⊆ starts π (k+1) W) (Q : Paths n j) :
      M π Q = 0 := ite_eq_right (fun he => hn he.1.sub)
  have hn (π : Perm (Fin n)) (hn : ¬ G ⊆ starts π (k+1) W) (Q : Paths n j) : N π Q = 0 := by
    have he (i : Fin n) : ¬ Portal.Largest L h r s H b D k W π Q i G := fun h => hn h.1.2.1
    simp [N,Portal.joint,Portal.part,he]
  have hm' (π : Perm (Fin n)) : Measurable (M π) := parcel_meas F.meas ..
  have hn' (π : Perm (Fin n)) : Measurable (N π) := Portal.joint_meas F.meas ..
  have h₁ (π : Perm (Fin n)) : Measurable (J π) := test_meas ..
  rw [← sum_add L _ _ hn' hm']
  apply classes (G:=G) (W:=W) (k:=k)
  · intro π hh; simp only [hz π hh,mul_zero,lintegral_zero]
  · intro π hh; simp only [sumCost,hz π hh,hn π hh,mul_zero,add_zero,lintegral_zero]
  intro σ
  exact money ha L W G σ (fun π => (h₁ π).mul (hm' π))
    (fun π => sumCost_meas _ _ (hn' π) (hm' π))
    (fun z => slice F l hG ht hr hl hu hH hD hm hκ W z.1 z.2)

end Bulk.Foyer
