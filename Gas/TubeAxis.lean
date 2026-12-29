module

public import Gas.TubeExponential
public import Gas.TubePass
public import Gas.RecordMean
public import Gas.Physics

/-! # One winding in either direction forces a nonzero first winding -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

def axisProbability (ρ L T : ℝ) (N : ℕ) :=
  boseMean ρ L T N fun _ u => if (∑ i, u i) ⟨0,Nat.zero_lt_succ 1⟩ = 0 then 0 else 1

namespace Tube
open Disk Bath Limit

variable {ρ L T : ℝ} {n k : ℕ}

def alongX (a : ℤ) : W := fun i => if i = 0 then a else 0

lemma norm_along (hL : 1 ≤ L) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    ‖period L (alongX a)‖ = L := by
  have hsq : ‖period L (alongX a)‖ ^ 2 = L^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    rcases ha with rfl|rfl <;> simp [alongX, Disk.period_apply]
  nlinarith [norm_nonneg (period L (alongX a))]

lemma wraps (hL : 1 ≤ L) (hT : 0 < T) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    Arrives L (1/T) (lineCount (1/T)) ⌊L⌋₊ (alongX a) := by
  have hz := norm_along hL ha
  intro x
  have hi := straight (z := period L (alongX a)) hL (one_div_pos.mpr hT) (by linarith) x
  rwa [hz] at hi

def nonzeroX (r : W) : ℝ≥0∞ := if r 0 = 0 then 0 else 1

theorem axis_hit (hρ : 1 ≤ ρ) (hL : 6 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) :
    rate ρ T ^ (⌊L⌋₊+1) / (4*ρ) ≤ axisProbability ρ L T (n+1) := by
  have hl : 1 ≤ L := by linarith
  have hp := wraps hl hT (a := 1) (.inl rfl)
  have hq := wraps hl hT (a := -1) (.inr rfl)
  have hc (v : W) : 1 ≤ nonzeroX (alongX 1 + v) + nonzeroX (alongX (-1) + v) := by
    simp only [nonzeroX,Pi.add_apply,alongX,↓reduceIte]
    split_ifs <;> first | omega | simp
  have hk := fit_length hρ hL hge (show 0 ≤ L by linarith) (by linarith)
  unfold axisProbability
  rw [show (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2) = 0 from rfl]
  refine covered_prob hρ hl hT hge hn (fun _ => 1) ?_ ?_ hk rfl hp hq hc
  · intro π u; dsimp only; split <;> simp
  · intro π u; simp only [nonzeroX]; split <;> simp

theorem axis_second (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    axisProbability ρ L T n ≤ windingMass ρ L T n / (partitionFunction (disk ρ) L T n 0).re := by
  let A : Record.Obs n := fun _ u => if (∑ i, u i) 0 = 0 then 0 else 1
  let B : Record.Obs n := fun _ u => (∑ i, (u i 0:ℝ))^2
  have ha : Record.UnitBound A := by intro π u; unfold A; split <;> simp
  have hb : Record.Valid ρ L T B := by
    intro π
    have ht := one_div_pos.mpr hT
    have := isFiniteMeasure_cellVol hL n
    exact (isFrame_closed hL n π).summable_weight
      (isDominated_planeKernel (measurable_disk ρ) L ht) hL ht isWeight_sq
  refine Record.monotone hρ hL hT (ha.valid ρ hL hT) hb ?_
  intro π u
  dsimp only
  split
  · exact sq_nonneg _
  next h =>
    rw [Finset.sum_apply] at h
    change (∑ i, u i 0) ≠ 0 at h
    have hi : (1:ℤ) ≤ (∑ i, u i 0)^2 := by
      have hp := sq_pos_of_ne_zero h
      omega
    exact_mod_cast hi

end Tube

theorem Disk.winding_floor {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 6 ≤ L →
      ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
      c * Real.exp (-C*L) ≤ axisProbability ρ L T (n+1) ∧
      L^2*T/(2*((n+1:ℕ):ℝ)) * axisProbability ρ L T (n+1) ≤ superfluidFraction (disk ρ) L T (n+1) ∧
      c * Real.exp (-C*L) ≤ superfluidFraction (disk ρ) L T (n+1) := by
  have hρ0 := one_pos.trans_le hρ
  obtain ⟨c,C,hc,hC,h⟩ := Tube.geometric (Tube.rate_pos hρ0 hT)
  let D := T / (4*ρ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min (c/(4*ρ)) (D*(c/(4*ρ))),C,by positivity,hC,fun n L hL hge hle => ?_⟩
  have hl : 0 < L := by linarith
  have h₀ : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  have h₁ : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 := by simpa using hle
  have hu : c/(4*ρ) * Real.exp (-C*L) ≤ axisProbability ρ L T (n+1) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (h L hl.le) (by positivity)).trans (Tube.axis_hit hρ hL hT h₀ h₁)
  have hm : L^2*T/(2*((n+1:ℕ):ℝ)) * axisProbability ρ L T (n+1) ≤
      superfluidFraction (disk ρ) L T (n+1) := by
    rw [(gibbs hρ hl hT n).2.2.2.1]
    exact mul_le_mul_of_nonneg_left (Tube.axis_second hρ hl hT _) (by positivity)
  have hd : D ≤ L^2*T/(2*((n+1:ℕ):ℝ)) := by
    rw [show D = T/(4*ρ) by rfl,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₁ hT.le]
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans hu,hm,?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul hd hu (by positivity) (hD.le.trans hd)).trans hm

end BoseGas2D.Gas
