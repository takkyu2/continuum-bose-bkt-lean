module

public import Bulk.RibbonSpatial

/-! # Integrate over all bins of the original marked labels -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

variable {V : Type} [Fintype V] {s : V → Set S}

/-- Only the marks are assigned bins. The interiors of paths are unrestricted. -/
def block (s : V → Set S) (P : Finset ι) (v : P → V) :=
  {X : ι → S | ∀ i : P, X i ∈ s (v i)}

structure Bins (k : ℕ) (u : ℝ≥0) (c : ℝ) (s : V → Set S) : Prop where
  meas : ∀ v, MeasurableSet (s v)
  cover : ∀ᵐ x ∂G.law, ∃! v, x ∈ s v
  near : ∀ v, ∀ x ∈ s v, ∀ y ∈ s v, Near G k u c x y

omit [Fintype ι] [DecidableEq ι] [Fintype V] in
lemma block_fixed (hs : ∀ a, MeasurableSet (s a)) (P : Finset ι) (v : P → V) :
    Fixed P (block s P v) where
  meas := by
    unfold block
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (hs _)
  keep X Y h := by
    change (∀ i : P, X i ∈ s (v i)) ↔ ∀ i : P, Y i ∈ s (v i)
    exact forall_congr' fun i => by rw [h _ i.property]

omit [DecidableEq ι] [Fintype V] in
lemma block_ae (h : ∀ᵐ x ∂G.law, ∃! v, x ∈ s v) (P : Finset ι) :
    ∀ᵐ X ∂joint ι G.law, ∃! v : P → V, X ∈ block s P v := by
  have hi : ∀ᵐ X ∂joint ι G.law, ∀ i : P, ∃! v, X i ∈ s v :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : ι => G.law) i.val).quasiMeasurePreserving.ae h
  filter_upwards [hi] with X hX
  choose v hv hu using hX
  exact ⟨v,hv,fun w hw => funext fun i => hu i _ (hw i)⟩

lemma sum_block (hb : Bins G k u c s) (P : Finset ι) {F : (ι → S) → ℝ} (hf : Nice F) :
    (∑ v : P → V, ∫ X in block s P v, F X ∂joint ι G.law) = ∫ X, F X ∂joint ι G.law := by
  have hw (v : P → V) := (block_fixed hb.meas P v).meas
  simp_rw [← integral_indicator (hw _)]
  rw [← integral_finsetSum univ (fun v _ => (hf.restrict (hw v)).int _)]
  apply integral_congr_ae
  filter_upwards [block_ae G hb.cover P] with X hX
  obtain ⟨v,hv,hu⟩ := hX
  rw [sum_eq_single_of_mem v (mem_univ _) _,Set.indicator_of_mem hv]
  exact fun w _ h => Set.indicator_of_notMem (fun hw => h (hu _ hw)) _

lemma sum_block_total (hb : Bins G k u c s) (P A : Finset ι) {F : Perm ι → (ι → S) → ℝ}
    (hf : ∀ π, Nice (F π)) :
    (∑ v : P → V, total G P k A (block s P v) F) =
      ∑ π ∈ sectionOf P k A, ∫ X, F π X ∂joint ι G.law := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun π _ => sum_block G hb P (hf π)

variable [DecidableEq V] [Nonempty V] {m : ℕ} {f : ℝ → ℝ}

lemma one_block (hb : Bins G k u c s) (hc : 1 ≤ c) (v : P → V) (h : A ⊆ P)
    (hm : 0 < m) (ha : A.card ≤ m) (hf : Half.Probe f)
    (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) (t : ℝ) :
    (∑ π ∈ sectionOf P k A, panel f π A m * sliceMass G (block s P v) π) ≤
      (m * primitive f (A.card/m) + ((Fintype.card V:ℝ)+1) + 16*t) *
        total G P k A (block s P v) (live G) +
      (16 * Real.exp (-t) * c^m) * total G P k A (block s P v) (free G u A) := by
  let w : ι → V := fun i => if hi : i ∈ P then v ⟨i,hi⟩ else Classical.arbitrary _
  have hw (i : ι) (hi : i ∈ A) (X) (hx : X ∈ block s P v) : X i ∈ s (w i) := by
    simpa [w,h hi] using hx ⟨i,h hi⟩
  refine sector_bound G hc (block_fixed hb.meas _ _) w hm ha hf hg ?_ t
  intro i hi j hj h' X hX
  exact hb.near (w i) _ (hw i hi _ hX) _ (by rw [h']; exact hw j hj _ hX)

end Bulk.Ribbon
