module

public import Bulk.LocalCrowded
public import Bulk.LocalSpatial

/-! # Subtract one capacity allowance per occupied bin -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {r ρ L A : ℝ} {n m : ℕ}

lemma by_bins {α : Type} [DecidableEq α] (B : Finset α) (b : Fin n → α)
    (hb : ∀ i, b i ∈ B) (W : Fin n → ℝ) (hW : ∀ i, 0 ≤ W i)
    {p R : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ R)
    (h : ∀ i (J : Finset (Fin n)), i ∉ J → (∀ j ∈ J, b i = b j) → R ≤ J.card → p ≤ W i) :
    p * (n - B.card * (R+1) : ℝ) ≤ ∑ i, W i := by
  let F := fun a => univ.filter (fun i => b i = a)
  have hn : ∑ a ∈ B, ((F a).card : ℝ) = n := by
    simpa [F] using sum_fiberwise_of_maps_to (s := univ)
      (t := B) (g := b) (fun i _ => hb i) (fun _ => (1 : ℝ))
  rw [← sum_fiberwise_of_maps_to (t:=B) (g:=b) (fun i _ => hb i)]
  have he : p * (n - B.card * (R+1) : ℝ) = ∑ a ∈ B, p * ((F a).card - (R+1)) := by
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

lemma spent_int (u : Window w r) (hw : Measurable w) (ha : 0 ≤ A)
    (L ρ : ℝ) (m : ℕ) (X : Fin n → Space) :
    IntegrableOn (spent (scaled w ρ) L A m X) u.U :=
  integrable_finsetSum _ fun i _ => clip_int u hw ha L ρ m i X

lemma per_config (u : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (ha : 0 < A) (hρ : 1 ≤ ρ) (hm : 1 ≤ m) (L : ℝ) (X : Fin n → Space)
    {α : Type} [DecidableEq α] (B : Finset α) (b : Fin n → α)
    (hb : ∀ i, b i ∈ B) (hnear : ∀ i j, b i = b j → ‖X i - X j‖ < u.δ) :
    A * volume.real u.K * (n - B.card * (A*ρ/u.η+1) : ℝ) ≤
      ∫ z in u.U, spent (scaled w ρ) L A m X z := by
  have hη := u.pos
  have hρ' := one_pos.trans_le hρ
  unfold spent
  rw [integral_finsetSum _ (fun i _ => clip_int u hw ha.le L ρ m i X)]
  exact by_bins B b hb _ (fun i => integral_nonneg fun z => (clip_range ha.le i _).1)
    (mul_nonneg ha.le measureReal_nonneg) (by positivity)
    (fun i J hj hj' => crowded u hw he ha hρ hm L X i J hj (fun j h => hnear i j (hj' j h)))

end Bulk.Local
