module

public import Bulk.QuayMarked
public import Bulk.QuayRemove

/-! # Exponential tail for actual mobile labels on all sufficiently fine grids -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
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
open Pier

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b H : ℝ, 1 ≤ b ∧ 0 < H ∧ ∀ A s x : ℝ, H ≤ A → 0 < s → 0 < x → x ≤ 1 →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m k : ℕ)
        (O : Fin m → Space), (n:ℝ) ≤ d*L^3 → Separated L (A/√d) O →
      (k+1:ℕ)*(1/T)*d ≤ δ → ∀ᶠ j in atTop,
      sample hv hL T n j (many L (A/√d) (s/√d) O k (x*(m/√d))) ≤
        7*(fac (-(x*strength v/8*size m d T))*Surf.Z v L T n) := by
  obtain ⟨b,H,hb,hH,h⟩ := marked hv hi
  refine ⟨max b (strength v),H,hb.trans (le_max_left _ _),hH,?_⟩
  intro A s x ha hs hx hx'
  obtain ⟨δ,hδ,hδ',h⟩ := h A s (x/8) ha hs (by positivity)
  refine ⟨min δ ((1/2)/strength v),by positivity,(min_le_left _ _).trans hδ',?_⟩
  intro d T hd hd' ht hcr
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left b (strength v)) hd.le
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right b (strength v)) hd.le
  filter_upwards [h d T hd (h₁.trans hd') (h₁.trans ht) hcr] with L he
  intro hL hT n m k O hn hO hk'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hk'
  have h₅ : d*strength v/T ≤ 1 := (div_le_one hT).mpr ((mul_comm _ _).le.trans (h₂.trans ht))
  have h₆ : (k+1:ℕ)*(d*strength v/T) ≤ 1/2 := by
    rw [show (k+1:ℕ)*(d*strength v/T) = (k+1:ℕ)*(1/T)*d*strength v by ring]
    exact (le_div_iff₀ hi).mp h₄
  have he' : x/8*(d*strength v/T*m/√d) ≤ ⌈x*(m/√d)*(d*strength v/T)/8⌉₊ := by
    rw [show x/8*(d*strength v/T*m/√d) = x*(m/√d)*(d*strength v/T)/8 by ring]
    exact Nat.le_ceil _
  filter_upwards [he hL hT n m k _ O _ hn hO h₃ (by positivity) h₅
    (by linarith [show 0 < d*strength v/T by positivity]) he',
    twice (unit hv hL hT n) (ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n))
      ENNReal.ofReal_ne_top] with j hh hj
  have hu := compare (j:=j) (T:=T) (U:=fun _ _ => 1) hv hL (fun _ => measurable_const)
    (remove (n:=n) (by positivity) h₅ h₆ L (A/√d) (s/√d) O (x*(m/√d)))
  have hx₀ : (x*(m/√d))*(d*strength v/T)/8 = x*strength v/8*size m d T := by unfold size;ring
  rw [hx₀] at hu hh
  have hb' : x*strength v/8*size m d T ≤ d*strength v/T*m/√d := by
    rw [← hx₀,show (x*(m/√d))*(d*strength v/T)/8 = (x/8)*(d*strength v/T*m/√d) by ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  refine hu.trans ((add_le_add (mul_le_mul_right hj _) (hh.trans (mul_le_mul_right
    (mul_le_mul_left (fac_le.mpr (neg_le_neg hb')) _) _))).trans_eq ?_)
  ring

end Bulk.Quay
