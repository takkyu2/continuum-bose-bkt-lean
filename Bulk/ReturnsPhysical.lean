module

public import Bulk.ReturnsBound

/-! # Packing at arbitrary fixed excess over the ideal transition density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Returns
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open Fen
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A ε : ℝ, H ≤ A → 0 < ε →
    ∃ d₀ δ : ℝ, 0 < d₀ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ 1 → B*d ≤ T → critical*(√T)^3 ≤ d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
    L₀ ≤ L → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ δ →
    let R := A/√d
    (∀ p, (∑ j, if torusNorm L (p-O j) < 4*R then (1:ℝ≥0∞) else 0) ≤ 1) →
    let N := fun (X : Fin n → Space) j => ∑ i, if torusNorm L (X i-O j) < 2*R then (1:ℝ) else 0
    let M := fun (X : Fin n → Space) j => Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) =>
      if ∀ i ∈ S, torusNorm L (X i-O j) < 2*R ∧ ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X l-X i)
      then (S.card:ℝ) else 0)
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (d*strength v/T/2*((∑ j, N X j) - ∑ j, M X j))) *
      ∑ π : Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (d*strength v/T/2*(ε*(m*(d*R^3))))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨B,H,hB,hH,h⟩ := Returns.bound hv hi
  refine ⟨B,H,hB,hH,?_⟩
  intro A ε hA he
  obtain ⟨d₀,δ,h₀,hδ,h⟩ := h A ε hA he
  refine ⟨d₀,δ,h₀,hδ,?_⟩
  intro d T hd hd₀ hd' ht hc
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le ht
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T hd hd₀ hd' ht hc)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O b hL hn hm hb hb' R hO N M
  have hl := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have hh : Separated L R O := hO
  have hs := h₀ L (max_le_iff.mp hL).2 n m O b hn hm hb hb' hh
  rw [moment_eq'] at hs
  have hx (X : Fin n → Space) (j : Fin m) : M X j = rank L R b (O j) X := by
    unfold M Rush.rank
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun S => ?_)
    unfold Rush.value
    split
    · rename_i hm'
      exact (ite_eq_left (show Clear L R b (O j) X S from hm')).symm
    rename_i hn'
    exact (ite_eq_right (show ¬Clear L R b (O j) X S from hn')).symm
  rw [Unfold.restrict_cell_pi]
  unfold Pond.mass mean at hs
  simp_rw [← heat_bose hv hl (one_div_pos.mpr hT),heat_sum] at hs
  simp_rw [hx]
  exact hs

end Bulk.Returns
