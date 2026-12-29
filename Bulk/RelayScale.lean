module

public import Bulk.RelayFront

/-! # A summable collision cost at dyadic powers of 32 -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset

variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [AddCommGroup D]
variable {F : (I → A) → D} {s t : Set I} {d e : D} {w v : Pair (I → A)}

abbrev Slot (j : ℕ) := Fin (32^j)


def amp (c : ℝ) := 1 + 64 / c^2
def fare (c : ℝ) (j : ℕ) := amp c * 2^j
def pairCost (c : ℝ) (j : ℕ) := fare c j * fare c j
def budget (c : ℝ) (j : ℕ) := Real.exp (4 * amp c ^ 4 * (1 - (1/2:ℝ)^j))
def ceiling (c : ℝ) := Real.exp (4 * amp c ^ 4)

theorem amp_ge (c : ℝ) : 1 ≤ amp c := le_add_of_nonneg_right (by positivity)
theorem fare_pos (c : ℝ) (j : ℕ) : 0 < fare c j :=
  mul_pos (one_pos.trans_le (amp_ge _)) (by positivity)
theorem pair_pos (c : ℝ) (j : ℕ) : 0 < pairCost c j := mul_pos (fare_pos ..) (fare_pos ..)

theorem fare_le {c r : ℝ} (hc : 0 < c) {j : ℕ} (hr : 0 < r) (h : r ≤ 64 * 32^j) :
    1 / (c * r ^ (-(1/10:ℝ)))^2 ≤ fare c j := by
  have aux : (32:ℝ) ^ (1/5:ℝ) = 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have aux' : (64:ℝ) ^ (1/5:ℝ) ≤ 64 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h1 : (32^j:ℝ) ^ (1/5:ℝ) = 2^j := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),aux]
  have h2 : r^(1/5:ℝ) ≤ 64 * 2^j := by
    refine (Real.rpow_le_rpow hr.le h (by norm_num : (0:ℝ) ≤ 1/5)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),h1]
    gcongr
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,show -(1/10:ℝ) * ↑(2:ℕ) = -(1/5) by norm_num,
    Real.rpow_neg hr.le,fare,amp]
  field_simp
  nlinarith [show 0 ≤ c^2 * 2^j by positivity]

theorem budget_step (c : ℝ) (j : ℕ) :
    budget c j * (1 + 2 * (pairCost c j * pairCost c j) / Fintype.card (Slot j)) ≤
      budget c (j+1) := by
  have he : 2 * (pairCost c j * pairCost c j) / Fintype.card (Slot j) =
      2 * amp c ^ 4 * (1/2:ℝ)^j := by
    rw [Fintype.card_fin,Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (32:ℝ) = 2^5 by norm_num,← pow_mul,mul_comm 5 j,pow_mul,div_pow,one_pow]
    unfold pairCost fare
    field_simp
  rw [he,budget,budget]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 1 + 2 * amp c ^ 4 * (1/2:ℝ)^j ≤ Real.exp (2 * amp c ^ 4 * (1/2:ℝ)^j)
      from (add_comm _ _).trans_le (Real.add_one_le_exp _)) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,pow_succ]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem budget_le (c : ℝ) (j : ℕ) : budget c j ≤ ceiling c := by
  apply Real.exp_le_exp.mpr
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

variable {c : ℝ} {j : ℕ}

theorem first {g : Slot 0 → D} (hg : ∀ i, g i = 0) :
    Front F s g (budget c 0) (pairCost c 0) := by
  rw [show budget c 0 = 1 by simp [budget]]
  apply front_zero _ _ hg
  simp only [pairCost,fare,pow_zero,mul_one]
  nlinarith [amp_ge c]

theorem Front.advance {g : Slot j → D} {g' : Slot (j+1) → D}
    (h : Front F s g (budget c j) (pairCost c j))
    {U : Slot j → Set I} {V : Slot (j+1) → Set I}
    (hU : Pairwise fun i l => Disjoint (U i) (U l))
    (hV : Pairwise fun i l => Disjoint (V i) (V l))
    (hs : Disjoint s (⋃ i, U i)) (ht : Disjoint (s ∪ ⋃ i, U i) (⋃ l, V l))
    (ht' : ((s ∪ ⋃ i, U i) ∪ ⋃ l, V l) ⊆ t)
    (hr : av (fun i => av fun l => loss (link F (U i) (V l) (g i) (g' l)
      (pairCost c j) (pairCost c (j+1)))) ≤ 1/16) :
    Front F t g' (budget c (j+1)) (pairCost c (j+1)) :=
  (h.step (Real.exp_pos _).le (pair_pos ..).le (pair_pos ..).le hU hV hs ht hr).mono
    ht' (budget_step c j) (pair_pos ..).le

theorem Front.arrive {g : Slot j → D}
    (h : Front F s g (budget c j) (pairCost c j))
    {U : Slot j → Set I}
    (hU : Pairwise fun i l => Disjoint (U i) (U l))
    (hs : Disjoint s (⋃ i, U i))
    (hr : av (fun i => loss (Can F (U i) (d - g i) (pairCost c j))) ≤ 1/16) :
    Can F Set.univ d (ceiling c) := by
  have hr' : av (fun i => av fun _ : Unit =>
      loss (link F (U i) ∅ (g i) d (pairCost c j) 1)) ≤ 1/16 := by
    simp only [av_const]
    refine le_trans (av_mono fun i => loss_mono ?_) hr
    intro hi
    exact ⟨_,0,by abel,hi,cheap _ _⟩
  have he := h.step (g' := fun _ : Unit => d) (V := fun _ => ∅)
    (Real.exp_pos _).le (pair_pos ..).le zero_le_one hU (by intro i l hil; simp) hs (by simp) hr'
  exact (he.mono (Set.subset_univ _) ((budget_step c j).trans (budget_le ..)) zero_le_one).finish
    (fun _ => rfl)

end Bulk.Relay
