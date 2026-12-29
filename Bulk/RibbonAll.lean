module

public import Bulk.RibbonBins
public import Bulk.RibbonClose

/-! # Sum all colorings and all eligible sets for a fixed set of marks -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {s : V → Set S}
  {f : ℝ → ℝ}

def mass (π : Perm ι) := ∫ X, live G π X ∂joint ι G.law

def bare (π : Perm ι) := weight G π 0 univ

omit [DecidableEq ι] in
lemma bare_nn (π : Perm ι) : 0 ≤ bare G π := integral_nonneg (route_nn _ _ _ _)

lemma mass_nn (π : Perm ι) : 0 ≤ mass G π := integral_nonneg (live_nn _ _)

lemma section_bound (hb : Bins G k u c s) (hc : 1 ≤ c) (A : Finset ι) (hm : 0 < P.card)
    (hf : Half.Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) (t : ℝ) :
    (∑ π ∈ sectionOf P k A, (panel f π A P.card - P.card * primitive f (A.card/P.card)) *
        mass G π) ≤
      ((Fintype.card V:ℝ)+1 + 16*t) * (∑ π ∈ sectionOf P k A, mass G π) +
      (16 * Real.exp (-t) * c^P.card) * (∑ π ∈ sectionOf P k A, bare G π) := by
  by_cases h : A ⊆ P
  · have hx := sum_le_sum (s:=univ) fun v _ =>
      one_block G hb hc v h hm (card_le_card h) hf hg t
    rw [sum_comm,sum_add_distrib,← mul_sum,← mul_sum,sum_block_total G hb P A (live_nice G),
      sum_block_total G hb P A (F:=free G u A) (fun _ => nice_route _ _ _ _)] at hx
    have hs (π : Perm ι) : ∑ v : P → V, panel f π A P.card *
        sliceMass G (block s P v) π = panel f π A P.card * mass G π := by
      rw [← mul_sum]
      exact congrArg (_ * ·) (sum_block G hb P (live_nice G π))
    simp_rw [hs] at hx
    have hv := sum_le_sum (s:=sectionOf P k A) (fun π _ => weight_anti G
      (π:=π) (A:=univ) (fun _ => by simp)
      (show (0 : ι → ℝ≥0) ≤ clock u A from fun _ => bot_le))
    have h₁ : 0 ≤ 16 * Real.exp (-t) * c^P.card := by
      have : 0 < c := by linarith
      positivity
    have hz := mul_le_mul_of_nonneg_left hv h₁
    change 16 * Real.exp (-t) * c^P.card *
      (∑ π ∈ sectionOf P k A, ∫ X, free G u A π X ∂joint ι G.law) ≤
      16 * Real.exp (-t) * c^P.card * (∑ π ∈ sectionOf P k A, bare G π) at hz
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    unfold mass at *
    linarith only [hx,hz]
  have he : sectionOf P k A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun π hπ => h ?_
    rw [← section_mem.mp hπ]
    exact active_sub _ _ _
  simp [he]

def residual (m : ℕ) (f : ℝ → ℝ) (π : Perm ι) (A : Finset ι) :=
  panel f π A m - m * primitive f (A.card/m)

lemma by_set (P : Finset ι) (k : ℕ) (F : Perm ι → Finset ι → ℝ) :
    ∑ A, ∑ π ∈ sectionOf P k A, F π A = ∑ π, F π (active π P k) := by
  simp only [sectionOf,sum_filter]
  rw [sum_comm]
  simp

lemma marks (hb : Bins G k u c s) (hc : 1 ≤ c) (hm : 0 < P.card)
    (hf : Half.Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) (t : ℝ) :
    (∑ π : Perm ι, residual P.card f π (active π P k) * mass G π) ≤
      ((Fintype.card V:ℝ)+1 + 16*t) * (∑ π : Perm ι, mass G π) +
      (16 * Real.exp (-t) * c^P.card) * (∑ π : Perm ι, bare G π) := by
  have h := sum_le_sum (s:=univ) fun A _ => section_bound G hb hc A hm hf hg t
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    by_set P k (fun π _ => mass G π),by_set P k (fun π _ => bare G π)] at h
  rw [← by_set P k (fun π A => residual P.card f π A * mass G π)]
  exact h

end Bulk.Ribbon
