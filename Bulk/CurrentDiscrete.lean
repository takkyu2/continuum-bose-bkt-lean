module

public import Bulk.CurrentPlan

/-! # From a small backward step to a forward multiplicative bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

lemma small_step (hK : K ≠ ∞) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (h : K ≤ V + ENNReal.ofReal x * K) :
    K ≤ ENNReal.ofReal (Real.exp (2*x))*V := by
  by_cases hV : V = ∞
  · rw [hV,ENNReal.mul_top (by positivity)]; exact le_top
  have hxk := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=x)) hK
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hV,hxk⟩) h
  rw [ENNReal.toReal_add hV hxk,ENNReal.toReal_mul,ENNReal.toReal_ofReal hx] at hu
  rw [← ENNReal.toReal_le_toReal hK (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) ENNReal.toReal_nonneg)
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ (2*x+1)*(1-x) by nlinarith)
    (ENNReal.toReal_nonneg (a:=K))
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*x+1)
  linarith

lemma discretize (hd : 0 < d) (hx : 0 ≤ x) (V : ℝ≥0∞)
    (P : ℝ → ℝ≥0∞ → Prop) (h₀ : P 0 V)
    (step : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ d → (a-b)*x ≤ 1/2 →
      ∀ U, P b U → P a (ENNReal.ofReal (Real.exp (2*((a-b)*x)))*U)) :
    P d (ENNReal.ofReal (Real.exp (2*(d*x)))*V) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*d*x)
  have hl' : (0:ℝ) < l := lt_of_le_of_lt (by positivity) hl
  let z := d/l
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z*x ≤ 1/2 := by
    rw [show z*x = d*x/l by unfold z;ring,div_le_iff₀ hl'];linarith
  have he : l*z = d := by unfold z;field_simp
  let G := fun a => ENNReal.ofReal (Real.exp (2*(a*x)))*V
  have hh (j : ℕ) (hj : j ≤ l) : P (j*z) (G (j*z)) := by
    induction j with
    | zero => simpa [G] using h₀
    | succ j ih =>
      have hj' : ((j+1:ℕ):ℝ)*z ≤ d := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hz.le).trans_eq he
      have he' : ((j+1:ℕ):ℝ)*z-j*z = z := by push_cast;ring
      have hs := step _ (j*z) (by positivity) (by linarith) hj' (by rw [he'];exact hz₁) _ (ih (by omega))
      unfold G at hs ⊢
      rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add] at hs
      rw [show 2*((((j+1:ℕ):ℝ)*z-j*z)*x)+2*(j*z*x) = 2*(((j+1:ℕ):ℝ)*z*x) by ring] at hs
      exact hs
  simpa only [he] using hh l le_rfl

end Bulk.Current
