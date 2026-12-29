module

public import Gas.ShortAxis
public import Gas.RecordMean
public import Gas.WindBand

/-! # A nonzero total winding requires a real cycle that winds -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- Probability that an actual permutation cycle of length greater than D winds on the torus. -/
def windCycleProb (ρ L T : ℝ) (N : ℕ) (D : ℝ) :=
  boseMean ρ L T N fun π u =>
    if ∃ i, D < ((orbit π i).card : ℝ) ∧ (∑ j ∈ orbit π i, u j) ≠ 0 then 1 else 0

namespace Record
open LoopChain Disk

variable {ρ L T D : ℝ} {n : ℕ}

def large (D : ℝ) : Obs n := fun π u =>
  if ∃ i, D < ((orbit π i).card : ℝ) ∧ (∑ j ∈ orbit π i, u j) ≠ 0 then 1 else 0

def zeroWind : Obs n := fun _ u => if ∑ j, u j = 0 then 1 else 0

lemma large_unit (D : ℝ) : UnitBound (large (n := n) D) := by
  intro π u; unfold large; split <;> simp

lemma zero_unit (n : ℕ) : UnitBound (zeroWind (n := n)) := by
  intro π u; unfold zeroWind; split <;> simp

lemma total_zero (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ)
    (h : ∀ i, (∑ j ∈ orbit π i, u j) = 0) : ∑ j, u j = 0 := by
  classical
  ext k
  rw [Finset.sum_apply,Pi.zero_apply]
  suffices (∑ j, (u j k : ℝ)) = 0 by exact_mod_cast this
  let b (x : Fin 2 → ℤ) := (x k : ℝ)
  have hf (i : Fin n) : loopWind b i π u = 0 := by
    have e : (∑ j ∈ orbit π i, u j k) = 0 := by
      rw [← Finset.sum_apply,h]; rfl
    have he : (∑ j ∈ orbit π i, (u j k : ℝ)) = 0 := by exact_mod_cast e
    rw [← he]
    simp only [loopWind,b,orbit,Finset.sum_filter]
    <;> congr!
  have hi := sq_total_le (b := b) π u
  simp only [hf,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,
    mul_zero] at hi
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

lemma alternatives (D : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    1 ≤ large D π u + zeroWind π u + shortX D π u + rot (shortX D) π u := by
  have hl := (large_unit D π u).1
  have hz := (zero_unit n π u).1
  have hx := (short_unit D π u).1
  have hy := ((short_unit (n := n) D).rotated π u).1
  by_cases h : ∑ j, u j = 0
  · have e : zeroWind π u = 1 := ite_eq_left h
    linarith
  obtain ⟨i,hi⟩ := not_forall.mp (mt (total_zero π u) h)
  rcases lt_or_ge D ((orbit π i).card : ℝ) with hd|hd
  · have e : large D π u = 1 := ite_eq_left ⟨i,hd,hi⟩
    linarith
  by_cases he : (∑ j ∈ orbit π i, u j 0) = 0
  · have hi' : (∑ j ∈ orbit π i, u j 1) ≠ 0 := by
      intro h1
      exact hi (by ext k; fin_cases k <;> simp [Finset.sum_apply,he,h1])
    have hn : (∑ j ∈ orbit π i, Turn.lifts n u j 0) ≠ 0 := by
      change (∑ j ∈ orbit π i, -(u j 1)) ≠ 0
      rwa [Finset.sum_neg_distrib,neg_ne_zero]
    have e : rot (shortX D) π u = 1 := ite_eq_left ⟨i,hd,hn⟩
    linarith
  have e : shortX D π u = 1 := ite_eq_left ⟨i,hd,he⟩
  linarith

theorem detection (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ ∀ L, 1 ≤ L → ∀ n : ℕ, ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 →
      1 - windProb ρ L T (n+1) 0 - C * Real.exp (-c*L) ≤ windCycleProb ρ L T (n+1) (ε*L) := by
  obtain ⟨ε,C,c,hε,hC,hc,H⟩ := shortX_bound hρ hT
  refine ⟨ε,2*C,c,hε,by positivity,hc,fun L hL n hn => ?_⟩
  have h := cover hρ (one_pos.trans_le hL) hT (large_unit (ε*L)) (zero_unit (n+1)) (short_unit (ε*L))
    (alternatives (ε*L))
  change 1 ≤ windCycleProb ρ L T (n+1) (ε*L) + windProb ρ L T (n+1) 0 +
    2*boseMean ρ L T (n+1) (shortX (ε*L)) at h
  linarith [H L hL n hn]

end Record
end BoseGas2D.Gas
