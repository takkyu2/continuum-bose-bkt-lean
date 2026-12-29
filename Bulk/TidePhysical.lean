module

public import Bulk.TideBound

/-! # Continuous-time long-cycle packing in terms of the physical kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v)
    (hi : 0 < strength v) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B d₀ θ ζ A u c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d →
    16*(d*strength v/T)*k ≤ C + Real.log k →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ ζ →
    let R := A/√d
    b ≤ 2*R → (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    (∀ j, Metric.ball (O j) R ⊆ cell L) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L}, ∑ π : Perm (Fin n),
      (if ∃ S : Finset (Fin n), m*u/√d ≤ S.card ∧ ∀ i ∈ S, k < (orbit π i).card ∧
        (∃ j, torusNorm L (X i-O j) < 2*R) ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
        then 0 else 1) * ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(c*(d/T)*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,h⟩ := bound hv hi hC
  refine ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,?_⟩
  intro d T k hd hd' ht ht' hk
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le ht
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T k hd hd' ht ht' hk)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O b hL hn hn' hm hb hζ' R hb' h hO
  have hl := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have hs := h₀ L (max_le_iff.mp hL).2 hl hT n m O b hn hn' hm hb hb' hζ' h hO
  rw [Unfold.restrict_cell_pi]
  refine le_trans (le_of_eq ?_) hs
  unfold trace mean
  refine congrArg _ (lintegral_congr fun P => sum_congr rfl fun π _ => ?_)
  rw [heat_sum]
  congr 1
  unfold miss
  split <;> split
  · rfl
  · rename_i he hn
    exact (hn he).elim
  · rename_i hn he
    exact (hn he).elim
  · rfl

end Bulk.Tide
