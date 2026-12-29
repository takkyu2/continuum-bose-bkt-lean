module

public import Bulk.RibbonWindow

/-! # Uniformity over compact intervals of positive thermal density -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Filter Topology Half Fugacity
open scoped ENNReal
variable {v : Space → ℝ≥0∞} {x ε L T : ℝ} {n : ℕ}

def ratio (n : ℕ) (L T : ℝ) := ((n+1:ℕ):ℝ) / (Real.sqrt T * L)^3

lemma ratio_pos (hL : 0 < L) (hT : 0 < T) (n : ℕ) : 0 < ratio n L T := by
  unfold ratio
  positivity

lemma enough {K D : ℝ} (hD : 0 < D) (hL : 0 < L) (hT : 0 < T)
    (hy : ratio n L T ≤ D) (hn : D*K^3 ≤ ((n+1:ℕ):ℝ)) : K ≤ Real.sqrt T * L := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  exact le_of_mul_le_mul_left (hn.trans ((div_le_iff₀ (by positivity :
    0 < (Real.sqrt T * L)^3)).mp hy)) hD

def Enclosed (ε : ℝ) (s : Set ℝ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v →
      0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
      ratio n L T ∈ s → ∀ f : ℝ → ℝ, Probe f →
      ConvexOn ℝ (Set.Icc 0 1) (fun t => t*f t) →
      tagMean v L T n (fun j => f (j/((n+1:ℕ):ℝ))) ≤ primitive f (escapedPart (ratio n L T)) + ε

lemma Enclosed.mono {s t : Set ℝ} (h : Enclosed ε t) (hs : s ⊆ t) : Enclosed ε s := by
  obtain ⟨δ,K,hδ,hK,h⟩ := h
  exact ⟨δ,K,hδ,hK,fun v L T n hv hL hT hi hn hy => h v L T n hv hL hT hi hn (hs hy)⟩

lemma Enclosed.union {s t : Set ℝ} (h : Enclosed ε s) (g : Enclosed ε t) :
    Enclosed ε (s ∪ t) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := h
  obtain ⟨η,J,hη,hJ,g⟩ := g
  refine ⟨min δ η,max K J,lt_min hδ hη,hK.trans (le_max_left _ _),?_⟩
  intro v L T n hv hL hT hi hn hy
  rw [le_min_iff] at hi
  rw [max_le_iff] at hn
  exact hy.elim (h v L T n hv hL hT hi.1 hn.1) (g v L T n hv hL hT hi.2 hn.2)

lemma local_window (hx : 0 < x) (he : 0 < ε) : ∃ s ∈ 𝓝 x, Enclosed ε s := by
  obtain ⟨δ,K,hδ,hK,h⟩ := physical hx (uniform_window hx (half_pos he))
  have hc : ContinuousAt escapedPart x := by
    unfold escapedPart
    fun_prop (disch := exact hx.ne')
  refine ⟨Metric.closedBall x δ ∩ {y | escapedPart x - ε/2 < escapedPart y},
    inter_mem (Metric.closedBall_mem_nhds _ hδ)
      (hc.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he)))),
    δ,max 1 ((x+δ)*K^3),hδ,le_max_left _ _,?_⟩
  rintro v L T n hv hl ht hi hn ⟨hy,hy'⟩ f hf hg
  rw [Metric.mem_closedBall,Real.dist_eq] at hy
  change escapedPart x - ε/2 < escapedPart (ratio n L T) at hy'
  have hs := enough (by positivity : 0 < x+δ) hl ht
    (show ratio n L T ≤ x+δ by linarith [(abs_le.mp hy).2]) ((max_le_iff.mp hn).2)
  have hh := h v L T n hv ht hs hi hy f hf hg
  rw [sample_tag hv hl ht] at hh
  have hh' := primitive_le hf (escaped_unit hx) (escaped_unit (ratio_pos hl ht n))
    (half_pos he).le (by linarith)
  change tagMean v L T n (fun j => f (j/((n+1:ℕ):ℝ))) ≤ _ at hh
  linarith

lemma middle_window (he : 0 < ε) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Enclosed ε (Set.Icc a b) := by
  apply isCompact_Icc.induction_on (p:=Enclosed ε)
  · exact ⟨1,1,one_pos,le_rfl,fun _ _ _ _ _ _ _ _ _ h => h.elim⟩
  · exact fun _ _ h g => g.mono h
  · exact fun _ _ h g => h.union g
  intro y hy
  obtain ⟨t,ht,h⟩ := local_window (ha.trans_le hy.1) he
  exact ⟨t,mem_nhdsWithin_of_mem_nhds ht,h⟩

end Bulk.Ribbon
