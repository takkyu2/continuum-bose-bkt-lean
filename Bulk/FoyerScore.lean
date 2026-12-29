module

public import Bulk.FoyerMean
public import Bulk.TrackLaw

/-! # A volume order lower bound for the average score per site -/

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


def lowerScore (g : ℕ) (κ₀ : ℝ) :=
  ((g^3:ℕ):ℝ≥0∞) * (((g^3-1:ℕ):ℝ≥0∞) * ENNReal.ofReal (κ₀^2/4))

lemma vertices (g : ℕ) [NeZero g] : Fintype.card (Vertex g) = g^3 := by
  simp only [Vertex,Fintype.card_prod,ZMod.card]
  ring

lemma good_score (hb : Relay.CutBound g p η κ₀) (w : Finset (Vertex g) → ℝ≥0∞)
    (hw : ∑ F, w F ≠ ⊤) (he : ∀ V : Finset (Vertex g), ∑ F with V ⊆ F, w F ≤
      ENNReal.ofReal ((η^4)^V.card) * ∑ F, w F) :
    lowerScore g κ₀ * ∑ F, w F ≤ ∑ F, w F * score g p η κ₀ F := by
  let K := ENNReal.ofReal (κ₀^2/4) * ∑ F, w F
  have h₁ : lowerScore g κ₀ * ∑ F, w F = ∑ x : Vertex g, ∑ y : Vertex g, if x = y then 0 else K := by
    have h₂ (x : Vertex g) :
        (∑ y : Vertex g, if x = y then 0 else K) = ((g^3-1:ℕ):ℝ≥0∞)*K := by
      have hs : (univ.filter fun y : Vertex g => x ≠ y) = univ.erase x := by
        ext y; simp [Ne,eq_comm]
      simp_rw [show ∀ y, (if x = y then 0 else K) = if x ≠ y then K else 0 from fun y => by simp]
      rw [← sum_filter,hs,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
        card_univ,vertices]
    simp only [h₂,sum_const,nsmul_eq_mul,card_univ,vertices,lowerScore,K,mul_assoc]
  rw [h₁]
  simp only [score,mul_sum]
  rw [sum_comm (f:=fun F x => ∑ y : Vertex g,
    w F * (if x = y then 0 else ENNReal.ofReal (worstMean η F (Spur.gain p κ₀ x y))))]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm (f:=fun F y => w F *
    (if x = y then 0 else ENNReal.ofReal (worstMean η F (Spur.gain p κ₀ x y))))]
  refine sum_le_sum fun y _ => ?_
  by_cases hn : x = y
  · simp [hn]
  simp only [ite_eq_right hn]
  exact hb w hw he x y

end Bulk.Foyer
