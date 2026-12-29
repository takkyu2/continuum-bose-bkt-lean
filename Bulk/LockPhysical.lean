module

public import Bulk.LockCap
public import Bulk.PortBound

/-! # Tube confinement for the true interacting periodic heat kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lock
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
variable {π : Perm (Fin n)} {R₀ : ℝ}
open Port
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d →
    d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → (k+1:ℕ)*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 8*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    (∀ j, Metric.ball (O j) R ⊆ cell L) →
    ∀ j : ℕ, (n ! : ℝ≥0∞)⁻¹ * (∑ π : Perm (Fin n), ∫⁻ X : Fin (j+1) → Fin n → Space,
      (if ∃ S : Finset (Fin n), x*(m/√d) ≤ S.card ∧
        (∀ i ∈ S, k+1 < (orbit π i).card ∧ (∃ l, torusNorm L (X 0 i-O l) < 2*R) ∧
          torusNorm L (X 0 ((π^(k+1)) i)-X 0 i) < s/√d ∧
          (∀ r : Fin (k+1), ∀ u, torusNorm L (X u ((π^r.val) i)-X 0 i) ≤ s/√d) ∧
          ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X 0 l-X 0 i) ∧
            b ≤ torusNorm L (X 0 ((π^(k+1)) l)-X 0 ((π^(k+1)) i))) ∧
        ∃ U ⊆ S, S.card ≤ (2*(k+1)+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k+1 → t ≤ k+1 →
          (π^r) i = (π^t) l → i = l ∧ r = t
        then 0 else 1) * ∏ u : Fin (j+1), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L ((1/T)/(j+1)) (X u) (fun i =>
          (if h : u.val+1 < j+1 then X ⟨u.val+1,h⟩ i else X 0 (π i)) + period L (w i)))
      ∂Measure.pi fun _ => Measure.pi fun _ => volume.restrict (cell L)) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T*(m/√d))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨B,D,θ,ζ,A,x,c,hB,hD,hθ,hζ,hA,hx,hc,h⟩ := Port.bound hv hi
  refine ⟨B,D,θ,ζ,A,x,c,hB,hD,hθ,hζ,hA,hx,hc,?_⟩
  intro s hs hs'
  obtain ⟨δ,hδ,h⟩ := h s hs hs'
  refine ⟨δ,hδ,?_⟩
  intro d T k hd hd' ht ht' hk'
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le ht
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T k hd hd' ht ht' hk')
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O b hL hn hn' hm hb hb' hζ' R h hO j
  have hl := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have he : Separated L (2*R) O := by
    unfold Separated
    rw [show 4*(2*R) = 8*R by ring]
    exact h
  have hh := h₀ L (max_le_iff.mp hL).2 hl hT n m O b hn hn' hm hb hb' hζ' he hO
  have hu := cap hv hl hT k j hh
  refine le_trans (le_of_eq ?_) hu
  unfold obs integral
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => lintegral_congr fun X => ?_)
  refine congrArg (· * _) ?_
  unfold Port.loss
  split <;> split
  · rfl
  · rename_i he hn
    exact (hn he).elim
  · rename_i hn he
    exact (hn he).elim
  · rfl

end Bulk.Lock
