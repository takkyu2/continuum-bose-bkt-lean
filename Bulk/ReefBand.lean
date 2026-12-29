module

public import Bulk.ReefRange
public import Bulk.BathPhysical

/-! # A finite cover by intervals of densities before the box limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
variable {D d₀ θ x η δ : ℝ}

lemma band (hd : 0 < d) (hs : 0 < s) {x : ℝ} (h : d ≤ x) (hD : x ≤ D) :
    ∃ j : ℕ, j ≤ ⌊D/s⌋₊ ∧ d+j*s ≤ x ∧ x ≤ d+j*s+s := by
  let j := ⌊(x-d)/s⌋₊
  have hp : 0 ≤ (x-d)/s := div_nonneg (by linarith) hs.le
  have hl : (j:ℝ) ≤ (x-d)/s := Nat.floor_le hp
  have hr : (x-d)/s < j+1 := Nat.lt_floor_add_one _
  refine ⟨j,Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le),?_,?_⟩
  · linarith [(le_div_iff₀ hs).mp hl]
  · linarith [(div_lt_iff₀ hs).mp hr]

lemma finite_cover {P : ℝ → ℝ → Prop} (hd : 0 < d) (hs : 0 < s)
    (h : ∀ x : ℝ, d ≤ x → x ≤ D → ∀ᶠ L : ℝ in atTop, P x L) :
    ∀ᶠ L : ℝ in atTop, ∀ x, d ≤ x → x ≤ D →
      ∃ y : ℝ, d ≤ y ∧ y ≤ x ∧ x ≤ y+s ∧ P y L := by
  have he (m : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, j ≤ m →
      d+j*s ≤ D → P (d+j*s) L := by
    induction m with
    | zero =>
      by_cases hh : d ≤ D
      · filter_upwards [h d le_rfl hh] with L hL j hj
        simpa [show j = 0 by omega,hh] using hL
      filter_upwards with L j hj
      simp [show j = 0 by omega,hh]
    | succ m ih =>
      by_cases hh : d+((m+1:ℕ):ℝ)*s ≤ D
      · have h₀ : d ≤ d+((m+1:ℕ):ℝ)*s := le_add_of_nonneg_right (by positivity)
        filter_upwards [ih,h _ h₀ hh] with L hl hu j hj h₁
        rcases eq_or_lt_of_le hj with rfl|h'
        · exact hu
        exact hl j (by omega) h₁
      filter_upwards [ih] with L hl j hj h₁
      exact hl j (by by_contra! h'; exact hh (by rwa [← show j = m+1 by omega])) h₁
  filter_upwards [he ⌊D/s⌋₊] with L hL x hx hx'
  obtain ⟨j,hj,h₁,h₂⟩ := band hd hs hx hx'
  exact ⟨d+j*s,le_add_of_nonneg_right (by positivity),h₁,h₂,hL j hj (h₁.trans hx')⟩

end Bulk.Reef
