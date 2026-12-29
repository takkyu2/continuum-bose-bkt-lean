module

public import Bulk.LocalAverage
public import Bulk.LocalMesh
public import Bulk.RemovalShift

/-! # Keep the heavy boxes selected by each configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}
lemma selected (I : Finset (Fin n)) {α : Type} [DecidableEq α] (B : Finset α) (b : Fin n → α)
    (hb : ∀ i ∈ I, b i ∈ B) (W : Fin n → ℝ) (hW : ∀ i, 0 ≤ W i)
    {p R : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ R)
    (h : ∀ i (J : Finset (Fin n)), i ∉ J → (∀ j ∈ J, b i = b j) → R ≤ J.card → p ≤ W i) :
    p * (I.card - B.card * (R+1) : ℝ) ≤ ∑ i ∈ I, W i := by
  let F := fun a => I.filter (fun i => b i = a)
  have hn : ∑ a ∈ B, ((F a).card : ℝ) = I.card := by
    simpa [F] using sum_fiberwise_of_maps_to (s := I)
      (t := B) (g := b) (fun i hi => hb i hi) (fun _ => (1 : ℝ))
  rw [← sum_fiberwise_of_maps_to (t:=B) (g:=b) (fun i hi => hb i hi)]
  have he : p * (I.card - B.card * (R+1) : ℝ) = ∑ a ∈ B, p * ((F a).card - (R+1)) := by
    rw [← mul_sum,sum_sub_distrib,hn,sum_const,nsmul_eq_mul]
  rw [he]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : (F a).card ≤ R+1
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr ha))
      (sum_nonneg fun i _ => hW i)
  have H (i : Fin n) (hi : i ∈ F a) : p ≤ W i := by
    refine h i ((F a).erase i) (notMem_erase _ _) ?_ ?_
    · intro j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp (mem_of_mem_erase hj)).2.symm
    · have hc : (((F a).erase i).card:ℝ)+1 = (F a).card := by
        exact_mod_cast card_erase_add_one hi
      linarith
  refine le_trans ?_ (sum_le_sum H)
  rw [sum_const,nsmul_eq_mul]
  nlinarith [mul_nonneg hp (show 0 ≤ R+1 by linarith)]

variable {k : ℕ} [NeZero k] {d : ℝ}

def busy (L M : ℝ) (k : ℕ) [NeZero k] (X : Fin n → Space) :=
  univ.filter (fun a => M ≤ (boxCount L k {a} X : ℝ))

lemma busy_size (L M : ℝ) (k : ℕ) [NeZero k] (X : Fin n → Space) :
    (busy L M k X).card = ∑ a : Fin 3 → ZMod k,
        if M ≤ (boxCount L k {a} X : ℝ) then 1 else 0 := by
  simp [busy,sum_boole]

lemma busy_count (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) [NeZero k] (X : Fin n → Space) :
    (n : ℝ) - k^3 * M ≤ boxCount L k (busy L M k X) X := by
  have he : (boxCount L k (busy L M k X) X : ℝ) =
      ∑ a ∈ busy L M k X, (boxCount L k {a} X:ℝ) := by
    let I := univ.filter fun i => boxOf L k (X i) ∈ busy L M k X
    have hi := card_eq_sum_card_fiberwise (s:=I) (t:=busy L M k X) (f:=fun i => boxOf L k (X i))
      (fun i h => (mem_filter.mp h).2)
    unfold boxCount
    norm_cast
    refine hi.trans (sum_congr rfl fun a ha => congrArg card ?_)
    ext i
    simp only [I,mem_filter,mem_univ,mem_singleton,true_and]
    exact and_iff_right_of_imp (fun h => h.symm ▸ ha)
  rw [he,busy,sum_filter,sub_le_iff_le_add,← Removal.sum_boxCount L (k:=k) X]
  have hk : (k:ℝ)^3 * M = ∑ _a : Fin 3 → ZMod k, M := by simp [sum_const,ZMod.card]
  rw [hk,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h <;> linarith

end Bulk.Local
