module

public import Bulk.ShiftCoin

/-! # Binomial weight near a prescribed target and the central window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {m n k j : ℕ}

lemma mass_anti {x y : ℝ} (h : |x| ≤ y) : localMass m y ≤ localMass m x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (1:ℝ)/(3*Real.sqrt m))
  rw [Real.exp_le_exp,neg_le_neg_iff]
  gcongr 2 * ?_ / _
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

lemma coin_target (hm : 1 ≤ m) {U : ℝ} (hU : 2*U ≤ m)
    (hk : |(k:ℝ)-m| ≤ U) : localMass m U ≤ coin (2*m) k := by
  rcases le_total m k with h | h
  · have e : |((k-m:ℕ):ℝ)| ≤ U := by rwa [Nat.cast_sub h]
    have h' : 2*(k-m) ≤ m := by
      have z : 2*((k-m:ℕ):ℝ) ≤ m := by linarith [le_abs_self ((k-m:ℕ):ℝ)]
      exact_mod_cast z
    simpa [Nat.add_sub_of_le h] using (mass_anti e).trans (coin_local hm h')
  · have e : |((m-k:ℕ):ℝ)| ≤ U := by rwa [Nat.cast_sub h,abs_sub_comm]
    have h' : 2*(m-k) ≤ m := by
      have z : 2*((m-k:ℕ):ℝ) ≤ m := by linarith [le_abs_self ((m-k:ℕ):ℝ)]
      exact_mod_cast z
    have hs : coin (2*m) (m+(m-k)) = coin (2*m) k := by
      unfold coin
      rw [show m+(m-k)=2*m-k by omega,Nat.choose_symm (show k ≤ 2*m by omega)]
    rw [← hs]
    exact (mass_anti e).trans (coin_local hm h')

def window (m : ℕ) := (range (⌊Real.sqrt m⌋₊+1)).image (m+·)
def alpha := Real.exp (-2)/3
lemma alpha_pos : 0 < alpha := by unfold alpha;positivity

lemma near_window (hk : k ∈ window m) : |(k:ℝ)-m| ≤ Real.sqrt m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rw [mem_range] at hi
  rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact (Nat.le_floor_iff (by positivity)).mp (by omega)

lemma window_radius (hm : 4 ≤ m) : 2*Real.sqrt m ≤ m := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

lemma window_sub (hm : 4 ≤ m) : window m ⊆ range (2*m+1) := by
  intro k hk
  have h := near_window hk
  have h' : (k:ℝ) ≤ 2*m := by linarith [le_abs_self ((k:ℝ)-m),window_radius hm]
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h'))

lemma window_mass (hm : 4 ≤ m) : alpha ≤ ∑ i ∈ window m, coin (2*m) i := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : (window m).card = ⌊Real.sqrt m⌋₊+1 := by
    rw [window,card_image_of_injective _ (add_right_injective m),card_range]
  refine le_trans ?_ (sum_le_sum (s:=window m) fun i hi =>
    coin_target (by omega) (window_radius hm) (near_window hi))
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Real.sqrt m)).le
    (by unfold localMass;positivity))
  unfold localMass alpha
  rw [Real.sq_sqrt hp.le,mul_div_cancel_right₀ _ hp.ne']
  have hs : 0 < Real.sqrt m := by positivity
  apply le_of_eq
  field_simp

end Bulk.RelayShift
