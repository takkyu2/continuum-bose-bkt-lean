module

public import Bulk.BlockFaults

/-! # Tail estimates for all ancestors and survival of a given site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Wire Classical

variable {b j k : ℕ} {M N : Mask} {x y z : Point}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Point → Prop}
    {p q : ℝ} {S : Finset Point}

lemma double_tail (hq : 0 ≤ q) (hq' : q ≤ 1/2) (j k : ℕ) :
    ∑ i ∈ Finset.Icc k j, q^(2^i : ℕ) ≤ 2 * q^(2^k : ℕ) := by
  rcases le_or_gt k j with h|h
  · let f := fun i : ℕ => -(q ^ (2^i : ℕ))
    have h1 (i : ℕ) : q^(2^i : ℕ) ≤ 2 * (f (i+1) - f i) := by
      have h2 : q^(2^i : ℕ) ≤ 1/2 := by
        exact (pow_le_of_le_one hq (by linarith) (by positivity : (2:ℕ)^i ≠ 0)).trans hq'
      unfold f
      rw [pow_succ,pow_mul]
      nlinarith [pow_nonneg hq (2^i : ℕ)]
    rw [show Finset.Icc k j = Finset.Ico k (j+1) by ext; simp only [Finset.mem_Icc,Finset.mem_Ico];omega]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_Ico_sub _ (by omega)]
    unfold f
    linarith [pow_nonneg hq (2^(j+1) : ℕ)]
  · rw [Finset.Icc_eq_empty_of_lt h,Finset.sum_empty]
    positivity

lemma Faults.above (h : Faults w F b S p) (hw : UnitLaw w)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q) (hq' : q ≤ 1/2)
    (M : Mask) (j k : ℕ) (z : Point) :
    chance w (FailAbove b M F S j k z) ≤ 2 * q^(2^k : ℕ) := by
  refine (hw.union_est (s := Finset.Icc k j) (fun i => FailAt b M F S i z)
    (fun _ he => he)).trans ?_
  exact (Finset.sum_le_sum (fun i _ => h.at_site hw hb hp hq M i z)).trans
    (double_tail (le_trans (by positivity) hq) hq' j k)

lemma leaf_down (hx : M (j+1) x) (hy : y ∈ Node b x) :
    leaves b M j y ⊆ leaves b M (j+1) x := by
  rw [leaves_on b hx]
  exact fun _ h => Finset.mem_biUnion.mpr ⟨y,hy,h⟩

omit [Fintype Ω] in
lemma leaf_missing (ω : Ω) (hm : z ∈ leaves b M j x) (hs : leaves b M j x ⊆ S)
    (hn : z ∉ leaves b (prune b M (F ω)) j x) :
    FailAbove b M F S j 0 z ω := by
  induction j generalizing x with
  | zero =>
    refine ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,le_rfl⟩,x,leaves_in _ _ _ _ hm,hs,leaves_mem hm,?_⟩
    intro h'
    apply hn
    have he := leaves_mem hm
    simpa [h'] using (show z = x by simpa [he] using hm)
  | succ j ih =>
    have h1 := leaves_mem hm
    by_cases hx : prune b M (F ω) (j+1) x
    · rw [leaves_on b h1] at hm
      obtain ⟨y,hy,hz⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨i,hi,h⟩ := ih hz ((leaf_down h1 hy).trans hs) (mt (fun h => leaf_down hx hy h) hn)
      exact ⟨i,Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp hi).2.trans (Nat.le_succ _)⟩,h⟩
    · exact ⟨_,Finset.mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,x,leaves_in _ _ _ _ hm,hs,h1,hx⟩

lemma Faults.lost_leaf (h : Faults w F b S p) (hw : UnitLaw w)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q) (hq' : q ≤ 1/2)
    (hm : z ∈ leaves b M j x) (hs : leaves b M j x ⊆ S) :
    chance w (fun ω => z ∉ leaves b (prune b M (F ω)) j x) ≤ 2 * q := by
  simpa using (hw.chance_mono (p := fun ω => z ∉ leaves b (prune b M (F ω)) j x)
    (fun ω => leaf_missing ω hm hs)).trans (h.above hw hb hp hq hq' M j 0 z)

end Bulk.Block
