module

public import Bulk.AvenueSelect

/-! # Exponential control for every subfamily of sites, on a common fine mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Avenue
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}


def Available (hv : IsRepulsive v) (hL : 0 < L) (T B X r u H b D α y : ℝ) (n c k : ℕ) :=
  ∀ (m : ℕ) (Z : Fin m → Space), 0 < m → Cane.Separated L X Z →
    (∀ i, Metric.ball (Z i) B ⊆ cell L) →
    ∀ᶠ j in atTop, sample hv hL T n j
      (Road.bill L (Porch.tick T j) B r u H b D c α Z (k+1)) ≤
      fac (-(m*y))*sample hv hL T n j (fun _ _ => 1)

lemma rare (hb : 0 < B) (hx : B ≤ X) (hl : B ≤ L) (hs : 10*B*((g:ℝ)^f) ≤ L)
    (ha : 0 ≤ α) (ha' : α ≤ 1) {y : ℝ} (hy : 0 < y)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y) n c k) :
    ∀ᶠ j in atTop, ∀ I ⊆ region g f,
      Walk.mean hv hL T α (Loss (n:=n) (j:=j) (risk L (Porch.tick T j) B r u H b D c k (center B)) I) ≤
        (fac (-y))^I.card * sample hv hL T n j (fun _ _ => 1) := by
  have hh (I : Finset Point) (hI : I ∈ (region g f).powerset) :
      ∀ᶠ j in atTop, Walk.mean hv hL T α (Loss (n:=n) (j:=j)
        (risk L (Porch.tick T j) B r u H b D c k (center B)) I) ≤
          (fac (-y))^I.card * sample hv hL T n j (fun _ _ => 1) := by
    have hm := mem_powerset.mp hI
    rcases I.eq_empty_or_nonempty with h|hi
    · subst I
      filter_upwards with j
      simp only [card_empty,pow_zero,one_mul]
      unfold Loss Walk.miss
      simp only [notMem_empty,IsEmpty.forall_iff,implies_true,ite_true]
      exact (Walk.constant hv hL T ha ha' (n:=n) (j:=j) (fun _ _ => 1)).le
    obtain ⟨m,Z,hm',hc,hz,hw⟩ := select hb hx hL hl hs hm hi
    have hZ (i : Fin m) : Metric.ball (Z i) B ⊆ cell L := by
      obtain ⟨z,hz,he⟩ := hw i
      rw [he];exact ball hb hs (hm hz)
    filter_upwards [he m Z hm' hz hZ] with j hj
    refine (Walk.subset hv hL T n j c k ha ha' _ _ _ _ _ _ _ hw).trans (hj.trans ?_)
    refine mul_le_mul_left ?_ _
    rw [fac,fac,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hc hy.le]))
  have ht := ((region g f).powerset.finite_toSet.eventually_all.mpr hh)
  filter_upwards [ht] with j hj I hI
  exact hj I (mem_powerset.mpr hI)

end Bulk.Avenue
