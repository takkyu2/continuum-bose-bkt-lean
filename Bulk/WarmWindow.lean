module

public import Bulk.WarmRatio

/-! # Uniform comparison with an arbitrary second dilute system in a compact density interval -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Bulk.Warm
open Fugacity AddOne

variable {D x ε : ℝ}

lemma local_gap (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
      ∀ (v w : Space → ℝ≥0∞) (L : ℝ) (n : ℕ),
      IsRepulsive v → IsRepulsive w → K ≤ L → strength v ≤ δ → strength w ≤ δ →
      |((n+1:ℕ):ℝ)/L^3-x| ≤ δ → step (partZ v L) n ≤ Real.exp ε * step (partZ w L) n := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    obtain ⟨δ,K,hδ,hK,h⟩ := uniform_iff.mp (gap_zero he)
    exact ⟨δ,K,hδ,hK,fun v w L n hv hw hL hi _ hd => h ⟨v,L,n⟩ hv hL hi hd w hw⟩
  obtain ⟨z,hz,h1,hs⟩ := solve hx
  have ht := (activity_lim hx hz h1 hs).log hz.ne'
  obtain ⟨δ,K,hδ,hK,h⟩ := uniform_iff.mp (ht.eventually (Metric.ball_mem_nhds _ (half_pos he)))
  refine ⟨δ,K,hδ,hK,fun v w L n hv hw hL hi hj hd => ?_⟩
  have hl := one_pos.trans_le (hK.trans hL)
  have hv' := h ⟨v,L,n⟩ hv hL hi hd
  have hw' := h ⟨w,L,n⟩ hw hL hj hd
  simp only [Real.dist_eq,abs_lt,Trial.ratio] at hv' hw'
  have hzv : 0 < step (partZ v L) n := div_pos (partZ_pos hv hl _) (partZ_pos hv hl _)
  have hzw : 0 < step (partZ w L) n := div_pos (partZ_pos hw hl _) (partZ_pos hw hl _)
  rw [← Real.log_le_log_iff hzv (mul_pos (Real.exp_pos _) hzw),
    Real.log_mul (Real.exp_pos _).ne' hzw.ne',Real.log_exp]
  linarith

def Window (P : (Space → ℝ≥0∞) → (Space → ℝ≥0∞) → ℝ → ℕ → Prop) (s : Set ℝ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v w : Space → ℝ≥0∞) (L : ℝ) (n : ℕ),
    IsRepulsive v → IsRepulsive w → K ≤ L → strength v ≤ δ → strength w ≤ δ →
    ((n+1:ℕ):ℝ)/L^3 ∈ s → P v w L n

lemma compact {s : Set ℝ} (hs : IsCompact s)
    {P : (Space → ℝ≥0∞) → (Space → ℝ≥0∞) → ℝ → ℕ → Prop}
    (h₀ : ∀ x ∈ s, ∃ t ∈ 𝓝 x, Window P t) : Window P s := by
  apply hs.induction_on (p:=Window P)
  · exact ⟨1,1,one_pos,le_rfl,fun _ _ _ _ _ _ _ _ _ h => h.elim⟩
  · rintro a b hab ⟨δ,K,hδ,hK,h⟩
    exact ⟨δ,K,hδ,hK,fun v w L n hv hw hL hi hj hd =>
      h v w L n hv hw hL hi hj (hab hd)⟩
  · rintro a b ⟨δ,K,hδ,hK,h⟩ ⟨η,J,hη,hJ,g⟩
    refine ⟨min δ η,max K J,lt_min hδ hη,hK.trans (le_max_left _ _),?_⟩
    intro v w L n hv hw hL hi hj hd
    rw [le_min_iff] at hi hj
    obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
    exact hd.elim (h v w L n hv hw hl hi.1 hj.1) (g v w L n hv hw hl' hi.2 hj.2)
  intro x hx
  obtain ⟨t,ht,h⟩ := h₀ x hx
  exact ⟨t,mem_nhdsWithin_of_mem_nhds ht,h⟩

lemma gap (D : ℝ) (he : 0 < ε) :
    Window (fun v w L n => step (partZ v L) n ≤ Real.exp ε * step (partZ w L) n)
      (Set.Icc 0 D) := by
  apply compact isCompact_Icc
  intro x hx
  obtain ⟨δ,K,hδ,hK,h⟩ := local_gap hx.1 he
  refine ⟨Metric.closedBall x δ,Metric.closedBall_mem_nhds _ hδ,δ,K,hδ,hK,?_⟩
  intro v w L n hv hw hL hi hj hd
  exact h v w L n hv hw hL hi hj (by simpa [Metric.mem_closedBall,Real.dist_eq] using hd)

end Bulk.Warm
