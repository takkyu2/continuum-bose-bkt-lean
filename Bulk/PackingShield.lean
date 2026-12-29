module

public import Bulk.PackingPrice
public import Bulk.ActivityRare
public import Bulk.ActivityLegs

/-! # Positive expansion at degrees proportional to the density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open Activity
variable [Fintype ι] [DecidableEq ι]
variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)] {C M δ q : ℝ}

structure Criteria (B A ζ τ r C M δ q : ℝ) : Prop where
  pos : 0 < q
  half : q ≤ 1/2
  scarce : M * (2 * toll B τ ζ) ≤ rare q (A*τ)
  cheap : price B A ζ τ r C M δ ≤ allowance q

theorem Family.shield (f : Family v L ζ A h B b c μ) (d : Scales v B τ r C M)
    (hd : (j+1:ℝ)*h ≤ δ) (e : Criteria B A ζ τ r C M δ q) (m : ℕ)
    (Γ : SimpleGraph ι) (hM : ∀ i : ι, (Γ.degree i : ℝ) ≤ M) :
    ∃ W, Shield (legs L f.gd.rep.measurable f.step.le m μ Γ) q W := by
  let X := legs L f.gd.rep.measurable f.step.le m μ Γ
  let F (i : ι) := occupation (j:=j) h τ ζ (b i) (c i)
  suffices hb : Budget X q (A*τ) F from ⟨_,hb.shield⟩
  have hmean (i) : ∫ w, F i w ∂μ i ≤ 2 * toll B τ ζ :=
    (f.law i).occupation_mean f.step f.gd.sep d.start
  have ht : 0 ≤ 2 * toll B τ ζ := mul_nonneg (by norm_num) (toll_pos B d.start f.gd.sep).le
  have hcard (i) : ((X.G.neighborFinset i).card : ℝ) ≤ M := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hM i
  refine ⟨e.pos,e.half,mul_pos f.gd.pos d.start,?_,fun i => occupation_int _ _ _ _ _ _,
    fun i => occupation_nn f.step d.start _ _ _,fun i => occupation_le f.step d.start _ _ _,
    fun i => (hmean i).trans ((le_mul_of_one_le_left ht d.size).trans e.scarce),?_,?_⟩
  · intro i x k ha y
    change ¬Γ.Adj i k at ha
    simp [X,legs,ha]
  · intro i
    refine (Finset.sum_le_sum fun k _ => hmean k).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hcard i) ht).trans e.scarce
  · intro i
    change ∀ᵐ w ∂μ i, _
    filter_upwards [(f.law i).start] with w hw
    have hn : i ∉ X.G.neighborFinset i := by simp
    refine le_trans (le_of_eq ?_) ((f.total d hd _ i hn (hcard i) m w hw).trans
      (add_le_add e.cheap le_rfl))
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [SimpleGraph.mem_neighborFinset] at hk
    have ha : Γ.Adj i k := hk
    simp [X,legs,ha]

end Bulk.Packing
