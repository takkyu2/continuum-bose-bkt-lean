module

public import Bulk.RibbonContrast

/-! # Disjoint exchange scores are bounded by the logarithmic comparison of two masses -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

def budget (P : Finset ι) (k : ℕ) (A : Finset ι) (W : Set (ι → S))
    (u : ℝ≥0) (c t : ℝ) :=
  t * total G P k A W (live G) + Real.exp (-t) * (c^A.card * total G P k A W (free G u A))

lemma levy_total (hc : 1 ≤ c) (hw : Fixed P W) (hm : used M = A)
    (hp : M.Pairwise separate) (hn : ∀ a ∈ M, ∀ X ∈ W, Near G k u c (X a.1) (X a.2)) (t : ℝ) :
    total G P k A W (fun π X => levy G k u c π ∅ M X * live G π X) ≤
      budget G P k A W u c t := by
  let H := fun π => levy G k u c π ∅ M
  let K := fun π X => Real.exp (H π X) * live G π X
  have h₁ (π : Perm ι) : Nice (H π) := levy_nice G (zero_le_one.trans hc) _ _ _ _ _
  have h₂ (π : Perm ι) : Nice (K π) := (h₁ _).exp.mul (live_nice G π)
  have h₃ (π) := (Nice.const t).mul (live_nice G (π : Perm ι))
  have h₄ (π) := (Nice.const (Real.exp (-t))).mul (h₂ π)
  have hh : total G P k A W (fun π X => H π X * live G π X) ≤
      total G P k A W (fun π X => t*live G π X + Real.exp (-t) * K π X) := by
    apply total_mono G hw (fun π => (h₁ π).mul (live_nice G π)) (fun π => (h₃ π).add (h₄ π))
    intro π _ X _
    have hb := mul_le_mul_of_nonneg_right (exp_tangent (H π X) t) (live_nn G π X)
    rwa [add_mul,mul_assoc] at hb
  rw [total_add G P k A W (F:=fun π X => t*live G π X) h₃
    (H:=fun π X => Real.exp (-t) * K π X) h₄,total_const,total_const] at hh
  exact hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (moment G hc hw hm hp hn) (Real.exp_pos _).le))

lemma deficit_total (hc : 1 ≤ c) (hw : Fixed P W) (hm : used M = A)
    (hp : M.Pairwise separate) (hn : ∀ a ∈ M, ∀ X ∈ W, Near G k u c (X a.1) (X a.2)) (t : ℝ) :
    (M.map (fun a => total G P k A W
      (fun π X => deficit G k u c π a ∅ X * live G π X))).sum ≤ 2 * budget G P k A W u c t := by
  let F := fun a (π : Perm ι) => deficit G k u c π a ∅
  let H := fun (M : List (ι × ι)) (π : Perm ι) X => levy G k u c π ∅ M X * live G π X
  have hf (a : ι × ι) (π) : Nice (F a π) := deficit_nice G (zero_le_one.trans hc) _ _ _ _ _
  have hh (N) (π) : Nice (H N π) :=
    (levy_nice G (zero_le_one.trans hc) _ _ _ _ N).mul (live_nice G π)
  have hr := levy_total G hc hw ((used_reverse M).trans hm) (reverse_sep hp)
    (fun a ha => hn a (List.mem_reverse.mp ha)) t
  rw [total_list G P k A W M hf (live_nice G),two_mul]
  refine le_trans ?_ (add_le_add (levy_total G hc hw hm hp hn t) hr)
  rw [← total_add G P k A W (hh M) (hh M.reverse)]
  refine total_mono G hw (fun π =>
    (list_nice M (f:=fun a => F a π) (fun a => hf a π)).mul (live_nice G π))
    (fun π => (hh M π).add (hh M.reverse π)) ?_
  intro π hπ X hX
  unfold H
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (levy_le G (zero_le_one.trans hc)
    (section_act hπ hm.subset) hp (fun a ha => hn a ha X hX)) (live_nn G π X)

lemma matching_total (hc : 1 ≤ c) (hw : Fixed P W) (hm : used M = A)
    (hp : M.Pairwise separate) (hn : ∀ a ∈ M, ∀ X ∈ W, Near G k u c (X a.1) (X a.2)) (t : ℝ)
    (F : ι × ι → Perm ι → ℝ) (hf : ∀ a π, 0 ≤ F a π ∧ F a π ≤ 1) :
    (M.map (fun a => total G P k A W (contrast G a (F a)))).sum ≤
      4 * budget G P k A W u c t := by
  have hs (a : ι × ι) (ha : a ∈ M) : ends a ⊆ A := by
    rw [← hm]
    exact fun _ hi => used_mem.mpr ⟨a,ha,hi⟩
  have h := list_mono M (fun a ha =>
    contrast_le G (zero_le_one.trans hc) hw (hs _ ha) (hn a ha) (F a) (hf a))
  rw [list_factor] at h
  linarith only [h,deficit_total G hc hw hm hp hn t]

end Bulk.Ribbon
