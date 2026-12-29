module

public import Bulk.DockBound

/-! # Separated real permutation segments in continuous time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d →
    d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → 0 < k → k*(1/T)*d ≤ δ →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 8*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), x*(m/√d) ≤ S.card ∧
        (∀ i ∈ S, k < (orbit π i).card ∧ (∃ j, torusNorm L (X i-O j) < 2*R) ∧
          torusNorm L (X ((π^k) i)-X i) < s/√d ∧ ∀ l ∈ S, i ≠ l →
            b ≤ torusNorm L (X l-X i) ∧ b ≤ torusNorm L (X ((π^k) l)-X ((π^k) i))) ∧
        ∃ U ⊆ S, S.card ≤ (2*k+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k → t ≤ k →
          (π^r) i = (π^t) l → i = l ∧ r = t
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T*(m/√d))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨B,D,θ,ζ,A,x,c,hB,hD,hθ,hζ,hA,hx,hc,h⟩ := bound hv hi
  refine ⟨B,D,θ,ζ,A,x,c,hB,hD,hθ,hζ,hA,hx,hc,?_⟩
  intro s hs hs'
  obtain ⟨δ,hδ,h⟩ := h s hs hs'
  refine ⟨δ,hδ,?_⟩
  intro d T k hd hd' ht ht' hk hk'
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le ht
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T k hd hd' ht ht' hk hk')
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O b hL hn hn' hm hb hb' hζ' R h hO
  have hl := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have he : Separated L (2*R) O := by
    unfold Separated
    rw [show 4*(2*R) = 8*R by ring]
    exact h
  have hh := h₀ L (max_le_iff.mp hL).2 hl hT n m O b hn hn' hm hb hb' hζ' he hO
  rw [Unfold.restrict_cell_pi]
  refine le_trans (le_of_eq ?_) hh
  unfold Tide.trace mean
  refine congrArg _ (lintegral_congr fun P => sum_congr rfl fun π _ => ?_)
  rw [heat_sum]
  congr 1
  unfold lost
  split <;> split
  · rfl
  · rename_i he hn
    exact (hn he).elim
  · rename_i hn he
    exact (hn he).elim
  · rfl

end Bulk.Dock
