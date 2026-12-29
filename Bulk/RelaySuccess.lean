module

public import Bulk.RelayRoute

/-! # Controlling all the scales of a route without independence of erasures -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Bulk.Cubic Layers

variable {n M j : ℕ} [NeZero n] {p q c : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

def Safe (μ : Measure (Mask n)) (r : ℝ) (P : Mask n → Prop) :=
  μ.real {m | ¬P m} ≤ r

theorem Safe.both {P Q : Mask n → Prop} {r t : ℝ} (h : Safe μ r P) (h' : Safe μ t Q) :
    Safe μ (r+t) (fun m => P m ∧ Q m) := by
  have hs : {m | ¬(P m ∧ Q m)} ⊆ {m | ¬P m} ∪ {m | ¬Q m} :=
    fun m hm => Classical.or_iff_not_imp_left.mpr fun h1 h2 => hm ⟨not_not.mp h1,h2⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add h h'))

theorem Safe.map {P Q : Mask n → Prop} {r t : ℝ} (h : Safe μ r P)
    (hr : r ≤ t) (h' : ∀ m, P m → Q m) : Safe μ t Q :=
  (measureReal_mono (μ := μ) (s₁ := {m | ¬ Q m}) (s₂ := {m | ¬ P m})
    (fun m hm hp => hm (h' m hp))).trans (le_trans h hr)

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def fraction (P : X → Y → Prop) := av fun i => av fun k => loss (P i k)

theorem fraction_le {P Q R : X → Y → Prop}
    (h : ∀ i k, P i k → Q i k → R i k) :
    fraction R ≤ fraction P + fraction Q := by
  unfold fraction
  rw [← av_add]
  refine av_mono fun i => ?_
  rw [← av_add]
  exact av_mono fun k => (loss_mono fun he : P i k ∧ Q i k => h _ _ he.1 he.2).trans (loss_and _ _)

theorem fraction_swap (P : X → Y → Prop) : fraction (fun i k => P k i) = fraction P :=
  av_comm (fun i k => loss (P k i))

def eps (j : ℕ) := (1/64:ℝ)^(j+1)

theorem small (j : ℕ) : eps j ≤ 1/64 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos j)).trans_eq (pow_one _)

theorem double_tail (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ tiny*q) (her : ErasureBound p μ)
    {l : Bool → Slot j → Layer n} (hl : ∀ b, Function.Injective (l b))
    {P : Bool → Slot j → Y → Mask n → Prop} (hP : ∀ b i y, Detect q (l b i) (P b i y)) :
    Safe μ (2*eps j) fun m => fraction (fun i y => ∀ b, P b i y m) ≤ 1/32 := by
  have hi : j + 1 ≤ Fintype.card (Slot j) := by
    rw [Fintype.card_fin]
    clear hP P hl l
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  have ht (b) : Safe μ (eps j) fun m => fraction (fun i y => P b i y m) ≤ 1/64 := by
    simp only [Safe,not_le,fraction]
    exact (split_tail hp hq hpq her (hl b) (hP b)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
  refine ((ht false).both (ht true)).map (by linarith) fun m h => ?_
  refine (fraction_le (P := fun i y => P false i y m) (Q := fun i y => P true i y m)
    (fun i y hf ht b => by cases b <;> assumption)).trans ?_
  linarith [h.1,h.2]

variable (z : Ends n)

def reach (M : ℕ) (c : ℝ) (j : ℕ) (m : Mask n) :=
  Front (total (field M m)) (used z j) (toHere z (j := j)) (budget c j) (pairCost c j)

theorem reaches (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ tiny*q) (her : ErasureBound p μ)
    (hc : 0 < c) (h : planarInput n M c q) (hj : Fits n j) :
    Safe μ ((1-(1/64:ℝ)^j)/8) (reach z M c j) := by
  induction j with
  | zero =>
    have hf (m : Mask n) : reach z M c 0 m := first (toHere_zero z)
    simp [Safe,hf]
  | succ j ih =>
    have h0 := hj.down (Nat.le_succ j)
    have h1 := double_tail hp hq hpq her (P := outTest z M c)
      (l := fun b => lane z b false (j := j)) (fun b => lane_inj z h0 b false)
      (fun b i k => detect_good hc h b _ _ _ (range_step z i k false b))
    have h2 := double_tail hp hq hpq her (P := inTest z M c (j := j))
      (l := fun b => lane z b true (j := j+1)) (fun b => lane_inj z hj b true)
      (fun b k i => detect_good hc h b _ _ _ ((range_step z i k true b).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))))
    refine ((ih h0).both (h1.both h2)).map ?_ fun m ⟨hprev,ho,hi⟩ => ?_
    · unfold eps
      rw [pow_succ _ (j+1),pow_succ]
      linarith [show 0 ≤ (1/64:ℝ)^j by positivity]
    · apply Front.advance hprev (band_disjoint z h0 false) (band_disjoint z hj true)
        (fresh z h0) (arrive_fresh z hj) (used_next z j)
      refine (fraction_le (link_of_good z (m := m) (M := M) (c := c) (j := j))).trans ?_
      rw [fraction_swap (fun k i => ∀ b, inTest z M c b k i m)]
      linarith

theorem success (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ tiny*q) (her : ErasureBound p μ)
    (hc : 0 < c) (h : planarInput n M c q) (hn : 2 ≤ n) :
    Safe μ (1/4) fun m => 1/(2*ceiling c) ≤ currentAffinity (M+M) m (z false) (z true) := by
  obtain ⟨j,hj,hj'⟩ := final_level hn
  have ht := double_tail hp hq hpq her
    (P := fun b i (_ : Unit) => lastTest z M c (j := j) b i)
    (l := fun b => lane z b false (j := j)) (fun b => lane_inj z hj b false)
    (fun b i _ => detect_good hc h b _ _ _ (range_final hj' _ _))
  refine ((reaches z hp hq hpq her hc h hj).both ht).map
    (by linarith [small j, show 0 ≤ (1/64:ℝ)^j by positivity]) fun m ⟨hprev,hf⟩ => ?_
  apply bank_lower
  apply Front.arrive (d := charge z) hprev (band_disjoint z hj false) (fresh z hj)
  simp only [fraction,av_const] at hf
  exact (av_mono (fun i => loss_mono (final_of_good z i (m := m) (c := c) (M := M)))).trans
    (hf.trans (by norm_num))

end Bulk.Relay
