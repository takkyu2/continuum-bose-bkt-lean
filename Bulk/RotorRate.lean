module

public import Bulk.ShiftThree

/-! # Lose an arbitrarily small constant fraction of the weight in total -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open RelayShift Finset Classical
variable {X E : Type} [Fintype X] [Nonempty X] [AddCommMonoid E]
  {a b c : ℝ} {r : E} {g : X → E} {f : E → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → X → E}
  {S U : Finset I}

theorem precise_rate :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ n u, R*u ≤ n → 1-(1/2:ℝ)^u ≤ factor n u := by
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (127/128:ℝ) < 1)
  let R := a+1
  have hr : 2 * (127/128:ℝ)^R ≤ 1/2 := by
    have he : (127/128:ℝ)^R ≤ 1/4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ a)).trans ha.le
    linarith
  refine ⟨R,Nat.succ_pos _,fun n u hr' => ?_⟩
  unfold factor
  have hb : 2^u * (127/128:ℝ)^n ≤ (1/2:ℝ)^u := by
    calc
      _ ≤ 2^u * (127/128:ℝ)^(R*u) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr') (by positivity)
      _ = (2*(127/128:ℝ)^R)^u := by rw [pow_mul,mul_pow]
      _ ≤ (1/2:ℝ)^u := pow_le_pow_left₀ (by positivity) hr u
  linarith

lemma extract_one {T : Finset I} (hf : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (hs : S ⊆ T) (h : ∀ i ∈ S, Pairs (G i) r)
    {u : ℕ} (hu : b ≤ factor S.card u)
    (h₀ : ∀ x, c ≤ pool G (T \ S) ((flipAvg r)^[u] f) x)
    (x : E) : b*c ≤ pool G T f x := by
  have ht : Disjoint S (T \ S) := disjoint_sdiff_self_right
  rw [← pool_many] at h₀
  have he := pool_bound hc hf h ht u h₀ x
  rw [union_sdiff_of_subset hs] at he
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hu hc]) he

lemma extract_three (hb : 0 ≤ b) {T : Fin 3 → Finset I} (hs : Pairwise (fun i j => Disjoint (T i) (T j)))
    {z : Fin 3 → E} (h : ∀ j, ∀ i ∈ T j, Pairs (G i) (z j))
    {u : ℕ} (hu : ∀ j, b ≤ factor (T j).card u)
    (hf : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (h₀ : ∀ x, c ≤ (flipAvg (z 2))^[u] ((flipAvg (z 1))^[u] ((flipAvg (z 0))^[u] f)) x)
    (x : E) : b*(b*(b*c)) ≤ pool G univ f x := by
  have h1 : T 1 ⊆ univ \ T 0 :=
    fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (hs (by decide : (1 : Fin 3) ≠ 0)) hi⟩
  have h2 : T 2 ⊆ (univ \ T 0) \ T 1 := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp
      (hs (by decide : (2 : Fin 3) ≠ 0)) hi⟩,disjoint_left.mp (hs (by decide : (2 : Fin 3) ≠ 1)) hi⟩
  refine extract_one hf (by positivity) (subset_univ _) (h 0) (hu 0) ?_ x
  refine extract_one (many_nn hf _ _) (by positivity) h1 (h 1) (hu 1) ?_
  exact extract_one (many_nn (many_nn hf _ _) _ _) hc h2 (h 2) (hu 2) (pool_ge _ _ h₀)

end Bulk.Roll
