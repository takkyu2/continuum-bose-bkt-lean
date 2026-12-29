module

public import BoseGas2D.Gas.Expansion

/-!
# Uniformly small pair defects

A pointwise comparison for the signed polynomial used in the arm expansion.
The degree enters linearly, so the number of simultaneously tested paths
can grow proportionally to the density. The set R records vertices for
which the inverse Bernoulli weight has already been paid.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace BoseGas2D.Gas.Star

open Expansion

variable {V : Type*} [Fintype V] [DecidableEq V]

def polynomial (d : Sym2 V → ℝ) (q : ℝ) (E : Finset (Sym2 V)) (R : Finset V) : ℝ :=
  ∑ F ∈ E.powerset, (-1) ^ F.card * (q ^ (touched F \ R).card)⁻¹ * ∏ e ∈ F, d e

variable {d : Sym2 V → ℝ} {q δ : ℝ} {E : Finset (Sym2 V)} {e : Sym2 V}

@[simp] theorem empty (d : Sym2 V → ℝ) (q : ℝ) (R : Finset V) :
    polynomial d q ∅ R = 1 := by simp [polynomial, touched_empty]

theorem ends (a b : V) : touched {s(a,b)} = {a,b} := by
  ext i
  simp [mem_touched, Sym2.mem_iff]

theorem card_split (F : Finset (Sym2 V)) (e : Sym2 V) (R : Finset V) :
    (touched (insert e F) \ R).card =
      (touched {e} \ R).card + (touched F \ (R ∪ touched {e})).card := by
  have h : touched (insert e F) \ R =
      (touched {e} \ R) ∪ (touched F \ (R ∪ touched {e})) := by
    rw [← singleton_union, touched_union]
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  rw [h, card_union_of_disjoint]
  exact disjoint_left.2 fun _ h h' => (mem_sdiff.mp h').2 (mem_union_right _ (mem_sdiff.mp h).1)

theorem insert_edge (d : Sym2 V → ℝ) (q : ℝ) (he : e ∉ E) (R : Finset V) :
    polynomial d q (insert e E) R =
      polynomial d q E R - d e * (q ^ (touched {e} \ R).card)⁻¹ *
        polynomial d q E (R ∪ touched {e}) := by
  unfold polynomial
  rw [sum_powerset_insert he, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun F hF => ?_)
  have h : e ∉ F := fun hh => he ((mem_powerset.mp hF) hh)
  rw [prod_insert h, card_insert_of_notMem h, card_split, pow_succ, pow_add q, mul_inv]
  ring

/-- A vertex outside the incidence set does not change any coefficient. -/
theorem ignore (d : Sym2 V → ℝ) (q : ℝ) {i : V} (h : ∀ e ∈ E, i ∉ e) (R : Finset V) :
    polynomial d q E (insert i R) = polynomial d q E R := by
  refine sum_congr rfl fun F hF => ?_
  have hi : i ∉ touched F := by
    intro hi
    obtain ⟨f,hf,hif⟩ := mem_touched.mp hi
    exact h f (mem_powerset.mp hF hf) hif
  have hs : touched F \ insert i R = touched F \ R := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj]
  rw [hs]

def Good (d : Sym2 V → ℝ) (q : ℝ) (E : Finset (Sym2 V)) : Prop :=
  ∀ R, 0 < polynomial d q E R ∧
    ∀ i, polynomial d q E (insert i R) ≤ 2 * polynomial d q E R

theorem step (hg : Good d q E) (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 ≤ d e) (hδ : d e ≤ δ)
    (he : e ∉ E) (R : Finset V) :
    polynomial d q (insert e E) R ≤ polynomial d q E R ∧
      polynomial d q E R - (4 * δ / q ^ 2) * polynomial d q E R ≤
        polynomial d q (insert e E) R := by
  rw [insert_edge d q he]
  have hpc := (hg (R ∪ touched {e})).1
  have htwo : (touched {e} \ R).card ≤ 2 := by
    refine (card_le_card sdiff_subset).trans ?_
    induction e with
    | _ a b =>
      rw [ends]
      exact (card_insert_le _ _).trans (by simp)
  have hmax : polynomial d q E (R ∪ touched {e}) ≤ 4 * polynomial d q E R := by
    induction e with
    | _ a b =>
      rw [ends, union_comm, insert_union, singleton_union]
      linarith only [(hg (insert b R)).2 a, (hg R).2 b]
  have hpow : (q ^ (touched {e} \ R).card)⁻¹ ≤ (q ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hq.le hq1 htwo)
  have hdδ := hd.trans hδ
  refine ⟨sub_le_self _ (by positivity), sub_le_sub_left ?_ _⟩
  calc
    _ ≤ δ * (q ^ 2)⁻¹ * (4 * polynomial d q E R) := by gcongr
    _ = _ := by ring


/-- Add a set of edges one by one. Each comparison is used on a proper
subset, with no lower bound on the size of the smaller graph. -/
theorem telescoping {r : ℝ} (hr : 0 ≤ r) (U : Finset (Sym2 V) → ℝ)
    (hstep : ∀ A ⊂ E, ∀ e ∈ E, e ∉ A → U (insert e A) ≤ U A ∧ U A - r * U A ≤ U (insert e A))
    (B D : Finset (Sym2 V)) (hb : Disjoint B D) (h : B ∪ D ⊆ E) :
    U (B ∪ D) ≤ U B ∧ U B - (D.card : ℝ) * r * U B ≤ U (B ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D he ih =>
    rw [union_insert] at h ⊢
    have hbe : e ∉ B := fun h0 => disjoint_left.mp hb h0 (mem_insert_self _ _)
    have hne : e ∉ B ∪ D := by simp [he, hbe]
    obtain ⟨heE, hsub⟩ := insert_subset_iff.mp h
    obtain ⟨hu,hl⟩ := ih (hb.mono_right (subset_insert _ _)) hsub
    have hlt := (ssubset_iff_of_subset hsub).mpr ⟨e,heE,hne⟩
    obtain ⟨ha,hb'⟩ := hstep _ hlt e heE hne
    refine ⟨ha.trans hu,?_⟩
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    linarith only [hb',hl,mul_le_mul_of_nonneg_left hu hr]

theorem add_edges {B : Finset (Sym2 V)}
    (ih : ∀ A ⊂ E, Good d q A)
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ) (hd : ∀ e ∈ E, 0 ≤ d e ∧ d e ≤ δ)
    (hb : B ⊆ E) (R : Finset V) :
    polynomial d q E R ≤ polynomial d q B R ∧
      polynomial d q B R - ((E \ B).card : ℝ) * (4 * δ / q ^ 2) * polynomial d q B R ≤
        polynomial d q E R := by
  have H := telescoping (E := E) (r := 4 * δ / q ^ 2) (by positivity)
    (fun F => polynomial d q F R)
    (fun A ha e he he' => step (ih A ha) hq hq1 (hd e he).1 (hd e he).2 he' R)
    B (E \ B) disjoint_sdiff_self_right (by rw [union_sdiff_of_subset hb])
  rwa [union_sdiff_of_subset hb] at H


/-- Degree times the maximal defect is the small parameter. -/
theorem good {K : ℕ} (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hk : (K : ℝ) * (4 * δ / q ^ 2) ≤ 1 / 2)
    (hdeg : ∀ v, (star E v).card ≤ K) (hd : ∀ e ∈ E, 0 ≤ d e ∧ d e ≤ δ) :
    Good d q E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have hprev : ∀ A ⊂ E, Good d q A := by
      intro A ha
      exact ih A ha (fun i => (card_le_card (filter_subset_filter _ ha.1)).trans (hdeg i))
        (fun e he => hd e (ha.1 he))
    intro R
    have hincident (i : V) (hi : (star E i).Nonempty) :
        0 < polynomial d q E R ∧ polynomial d q E (insert i R) ≤ 2 * polynomial d q E R := by
      let B := E \ star E i
      have hBE : B ⊂ E := sdiff_ssubset (filter_subset _ _) hi
      have hpos := (hprev B hBE R).1
      have hsmall : ((E \ B).card : ℝ) * (4 * δ / q ^ 2) ≤ 1 / 2 := by
        have hb : E \ B ⊆ star E i := by
          intro e he
          exact of_not_not fun hn => (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩)
        have hcard := (card_le_card hb).trans (hdeg i)
        exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)) hk
      have hl := (add_edges hprev hq hq1 hδ hd hBE.1 R).2
      have hu := (add_edges hprev hq hq1 hδ hd hBE.1 (insert i R)).1
      have hn : ∀ f ∈ B, i ∉ f := fun _ hf hif =>
        (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨(mem_sdiff.mp hf).1,hif⟩)
      rw [ignore d q hn] at hu
      have hlim := mul_le_mul_of_nonneg_right hsmall hpos.le
      constructor <;> linarith only [hpos,hl,hu,hlim]
    have hp : 0 < polynomial d q E R := by
      rcases E.eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · rw [h0,empty]; norm_num
      · induction e with
        | _ a b => exact (hincident a ⟨_,mem_filter.mpr ⟨he, Sym2.mem_mk_left a b⟩⟩).1
    refine ⟨hp,fun i => ?_⟩
    by_cases hi : (star E i).Nonempty
    · exact (hincident i hi).2
    have hn : ∀ f ∈ E, i ∉ f := fun f hf hif => hi ⟨f,mem_filter.mpr ⟨hf,hif⟩⟩
    rw [ignore d q hn]
    linarith

theorem antitone {K : ℕ} (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hk : (K : ℝ) * (4 * δ / q ^ 2) ≤ 1 / 2)
    (hdeg : ∀ v, (star E v).card ≤ K) (hd : ∀ e ∈ E, 0 ≤ d e ∧ d e ≤ δ)
    {B : Finset (Sym2 V)} (hb : B ⊆ E) (R : Finset V) :
    polynomial d q E R ≤ polynomial d q B R :=
  (add_edges (fun A ha => good hq hq1 hδ hk
    (fun i => (card_le_card (filter_subset_filter _ ha.1)).trans (hdeg i))
    (fun e he => hd e (ha.1 he))) hq hq1 hδ hd hb R).1


section Means

variable {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
    (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : Sym2 V → (∀ v, Ω v) → ℝ}
    (hm : ∀ e, Measurable (f e)) (h01 : ∀ e ω, 0 ≤ f e ω ∧ f e ω ≤ 1)

include hm h01

theorem integrable (E : Finset (Sym2 V)) (q : ℝ) :
    Integrable (fun ω => polynomial (fun e => f e ω) q E ∅) (Measure.pi P) :=
  integrable_finsetSum _ fun F _ => (integrable_prod_edges P hm h01 F).const_mul _

theorem integral (S : Finset V) (q : ℝ) :
    ∫ ω, polynomial (fun e => f e ω) q (inside G.edgeFinset S) ∅ ∂Measure.pi P =
      expansionWeight P G f q S := by
  rw [expansionWeight_eq]
  unfold polynomial
  rw [integral_finsetSum]
  · simp only [sdiff_empty, integral_const_mul, term]
  · intro F _
    exact (integrable_prod_edges P hm h01 F).const_mul _

/-- The positive representation under a pointwise bound, with no
exponential loss in the degree. -/
theorem expansion {K : ℕ} (hq : 0 < q) (hq1 : q ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hk : (K : ℝ) * (4 * δ / q ^ 2) ≤ 1 / 2)
    (hdeg : ∀ v, G.degree v ≤ K) (hd : ∀ e ∈ G.edgeFinset, ∀ ω, f e ω ≤ δ) :
    (∀ S, 0 < expansionWeight P G f q S) ∧
    (∫ ω, ∏ e ∈ G.edgeFinset, (1 - f e ω) ∂Measure.pi P =
        ∑ S : Finset V, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) *
          expansionWeight P G f q S) ∧
    ∀ A : Finset V, ∑ S : Finset V with A ⊆ S,
        q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * expansionWeight P G f q S ≤
      (3 * q) ^ A.card * ∫ ω, ∏ e ∈ G.edgeFinset, (1 - f e ω) ∂Measure.pi P := by
  have hdeg' (S : Finset V) (v : V) : (star (inside G.edgeFinset S) v).card ≤ K := by
    refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
    rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hdeg v
  have hd' (S : Finset V) (ω : ∀ v, Ω v) :
      ∀ e ∈ inside G.edgeFinset S, 0 ≤ f e ω ∧ f e ω ≤ δ :=
    fun e he => ⟨(h01 e ω).1,hd e (mem_inside.mp he).1 ω⟩
  have hq2 : q ≤ 1 := by linarith
  have hpos (S : Finset V) : 0 < expansionWeight P G f q S := by
    rw [← integral P G hm h01]
    have h (ω : ∀ v, Ω v) := (good hq hq2 hδ hk (hdeg' S) (hd' S ω) ∅).1
    rw [integral_pos_iff_support_of_nonneg (fun ω => (h ω).le) (integrable P hm h01 _ _)]
    have hs : Function.support (fun ω => polynomial (fun e => f e ω) q (inside G.edgeFinset S) ∅) =
        Set.univ := Set.eq_univ_of_forall fun ω => (h ω).ne'
    rw [hs, measure_univ]
    exact one_pos
  have hid := expansion_identity P G hm h01 hq
  refine ⟨hpos,hid,fun A => ?_⟩
  rw [hid]
  refine sum_superset_le hq.le hq1 hpos (fun S i _ => ?_) A
  refine le_trans ?_ (le_mul_of_one_le_left (hpos (S.erase i)).le (by norm_num : (1:ℝ) ≤ 3/2))
  rw [← integral P G hm h01, ← integral P G hm h01]
  apply integral_mono (integrable P hm h01 _ _) (integrable P hm h01 _ _)
  intro ω
  refine antitone hq hq2 hδ hk (hdeg' S) (hd' S ω) ?_ _
  intro e he
  exact mem_inside.mpr ⟨(mem_inside.mp he).1,fun v hv =>
    erase_subset _ _ ((mem_inside.mp he).2 v hv)⟩

end Means

end BoseGas2D.Gas.Star
