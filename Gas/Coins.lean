module

public import BoseGas2D.Gas.ChoiceCoins
public import BoseGas2D.Gas.FlagMix

/-!
# Superadditivity in the number of coins per active edge

Conditioning only on total divergence allows at least the residual
variance from conditioning each independent group on its own divergence.
The argument uses the least squares characterization even for empty sectors.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace BoseGas2D.Gas.Groups

open Planar

theorem split_sq {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (a : ℝ)
    (ha : a = (∑ x, f x) / Fintype.card X) :
    ∑ x, (f x - a) ^ 2 + Fintype.card X * a ^ 2 = ∑ x, f x ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h : ∑ x, f x = Fintype.card X * a := by rw [ha]; field_simp
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, h]
  ring

/-- Least squares residual on a product where only the sum is observed. -/
theorem product {X Y D : Type*} [Fintype X] [Fintype Y] [Nonempty X] [AddCommGroup D]
    {A : X → ℝ} {B : Y → ℝ} {F : X → D} {G : Y → D} {v w : ℝ}
    (hv : ∀ h : D → ℝ, Fintype.card X * v ≤ ∑ x, (A x - h (F x)) ^ 2)
    (hw : ∀ h : D → ℝ, Fintype.card Y * w ≤ ∑ y, (B y - h (G y)) ^ 2)
    (g : D → ℝ) :
    (Fintype.card X : ℝ) * Fintype.card Y * (v + w) ≤
      ∑ x, ∑ y, (A x + B y - g (F x + G y)) ^ 2 := by
  let R (x : X) (y : Y) := A x + B y - g (F x + G y)
  let h (d : D) := (∑ x, (g (F x + d) - A x)) / Fintype.card X
  let b (y : Y) := B y - h (G y)
  have hc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hmean (y : Y) : b y = (∑ x, R x y) / Fintype.card X := by
    unfold b h R
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hstep (y : Y) :
      Fintype.card X * v + Fintype.card X * (b y) ^ 2 ≤ ∑ x, (R x y) ^ 2 := by
    rw [← split_sq (fun x => R x y) (b y) (hmean y)]
    refine add_le_add_left ((hv (fun d => g (d + G y) - B y + b y)).trans_eq ?_) _
    exact sum_congr rfl fun x _ => by unfold R; ring
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum fun y _ => hstep y)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hsecond : Fintype.card Y * w ≤ ∑ y, b y ^ 2 := hw h
  linarith only [mul_le_mul_of_nonneg_left hsecond hc.le]

variable {n i j : ℕ} [NeZero n]

def join (n i j : ℕ) : Coins n i × Coins n j ≃ Coins n (i + j) where
  toFun a e := Fin.addCases (motive := fun _ => Bool) (a.1 e) (a.2 e)
  invFun a := (fun e k => a e (Fin.castAdd j k), fun e k => a e (Fin.natAdd i k))
  left_inv a := by ext e k <;> simp
  right_inv a := by
    funext e k
    refine Fin.addCases (fun x => ?_) (fun y => ?_) k <;> simp

omit [NeZero n] in
theorem current_join (m : Mask n) (a : Coins n i) (b : Coins n j) :
    current m (join n i j (a,b)) = current m a + current m b := by
  funext e
  simp only [Pi.add_apply, current, join, Equiv.coe_fn_mk]
  cases m e
  · rw [Fin.sum_univ_add]; simp
  · simp

theorem transport_add (a b : Edge n → ℤ) :
    currentTransport (a + b) = currentTransport a + currentTransport b := by
  simp [currentTransport, mul_add, sum_add_distrib]

theorem div_add (a b : Edge n → ℤ) :
    divergence (a + b) = divergence a + divergence b := by
  funext x
  simp only [divergence, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem superadditive (m : Mask n) (i j : ℕ) :
    condVariance i m + condVariance j m ≤ condVariance (i + j) m := by
  have hcard : (0 : ℝ) < Fintype.card (Coins n (i + j)) := Currents.total_pos
  refine (le_div_iff₀ hcard).mpr ?_
  rw [mul_comm, ← Fintype.card_congr (join n i j), Fintype.card_prod, Nat.cast_mul,
    ← Equiv.sum_comp (join n i j), Fintype.sum_prod_type]
  change _ ≤ ∑ a, ∑ b, (currentTransport (current m (join n i j (a,b))) -
    Currents.sectorMean (i+j) m (divergence (current m (join n i j (a,b))))) ^ 2
  simp_rw [current_join, transport_add, div_add]
  exact product (Choice.condVariance_mul_le (M := i) m) (Choice.condVariance_mul_le (M := j) m) _

theorem repeat_lower (m : Mask n) (i j : ℕ) :
    j * condVariance i m ≤ condVariance (i * j) m := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    unfold condVariance coinMean
    positivity
  | succ j ih =>
    rw [Nat.mul_succ, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left ih _).trans (superadditive m _ _)

theorem repeat_mean {p : ℝ} (hp : 0 ≤ p) (F : Finset (Vertex n)) (i j : ℕ) :
    j * worstMean p F (condVariance i) ≤ worstMean p F (condVariance (i * j)) := by
  refine le_csInf (FlagMix.nonempty_means hp F _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have := hμ.prob
  have h : worstMean p F (condVariance i) ≤ ∫ m, condVariance i m ∂μ := by
    refine csInf_le ?_ ⟨μ, hμ, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨ν, _, rfl⟩
    exact integral_nonneg fun m => by unfold condVariance coinMean; positivity
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (j : ℝ))).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..) fun m => repeat_lower m i j

end BoseGas2D.Gas.Groups
