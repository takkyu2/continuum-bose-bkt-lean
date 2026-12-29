module

public import Bulk.RibbonScene
public import Bulk.RibbonLinear

/-! # Bound an exponential moment by a free mass in the same sector -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  [Fintype ι] {π : Perm ι} {k : ℕ} {A B P R T : Finset ι} {e a : ι × ι}
  {u : ℝ≥0} {c : ℝ} {X : ι → S}
  {M : List (ι × ι)} {W : Set (ι → S)}

def free (u : ℝ≥0) (A : Finset ι) (π : Perm ι) := route G π (clock u A) univ

def live (π : Perm ι) (X : ι → S) :=
  route G π 0 univ X * Real.exp (-energy G.E ∅ X)

lemma live_nice (π : Perm ι) : Nice (live G π) :=
  (nice_route _ _ _ _).mul (nice_energy G.nonneg G.measurable _)

lemma live_nn (π : Perm ι) (X : ι → S) : 0 ≤ live G π X :=
  mul_nonneg (route_nn _ _ _ _ _) (Real.exp_pos _).le

lemma density_empty (k : ℕ) (u : ℝ≥0) (π : Perm ι) :
    density G k u π ∅ = live G π := by
  have h : clock u (∅ : Finset ι) = 0 := by ext; simp [clock]
  funext X
  simp only [density,live,h,middle_empty]

lemma scene_le (hc : 0 ≤ c) (hw : Fixed P W) (hm : used M ⊆ A) (hr : R ⊆ A)
    (hp : M.Pairwise separate) (hd : Disjoint (used M) R)
    (hn : ∀ a ∈ M, ∀ X ∈ W, Near G k u c (X a.1) (X a.2)) :
    total G P k A W (fun π => scene G k u c π R M) ≤
      c^M.length * total G P k A W (free G u (R ∪ used M)) := by
  induction M generalizing R with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,used_nil,union_empty]
    refine total_mono G hw (fun π => scene_nice G hc _ _ _ _ _)
      (fun π => nice_route _ _ _ _) fun π _ X _ => ?_
    rw [scene,levy_nil,Real.exp_zero,one_mul,density,free]
    exact mul_le_of_le_one_right (route_nn _ _ _ _ _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (energy_nn G.nonneg _ _)))
  | cons e M ih =>
    rw [used_cons,union_subset_iff] at hm
    rw [used_cons,disjoint_union_left] at hd
    have hs := used_extend hp
    let C := fun π => scene G k u c π (R ∪ ends e) M
    have h₀ : total G P k A W (fun π => scene G k u c π R (e::M)) ≤
        total G P k A W (fun π X => c * C π X) :=
      total_switch G hw hm.1 (fun π => scene_nice G hc _ _ _ _ _)
        (fun π => (Nice.const c).mul (scene_nice G hc _ _ _ _ _))
        (fun π hπ X hx => peel G (section_act hπ hm.2) (section_act hπ hm.1) hs
          (section_act hπ hr) hd.1 (hn e (by simp) X hx))
    rw [total_const] at h₀
    have hh := ih hm.2 (union_subset hr hm.1) (List.pairwise_cons.mp hp).2
      (disjoint_union_right.mpr ⟨hd.2,hs.symm⟩)
      (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    rw [used_cons,← union_assoc,List.length_cons,pow_succ',mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_left hh hc)

lemma moment (hc : 1 ≤ c) (hw : Fixed P W) (hm : used M = A)
    (hp : M.Pairwise separate) (hn : ∀ a ∈ M, ∀ X ∈ W, Near G k u c (X a.1) (X a.2)) :
    total G P k A W (fun π X => Real.exp (levy G k u c π ∅ M X) * live G π X) ≤
      c^A.card * total G P k A W (free G u A) := by
  have h := scene_le G (zero_le_one.trans hc) hw hm.subset (empty_subset _) hp (by simp) hn
  have he : (fun π : Perm ι => scene G k u c π ∅ M) =
      fun π X => Real.exp (levy G k u c π ∅ M X) * live G π X := by
    funext π X
    rw [scene,density_empty]
  rw [he,empty_union,hm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (by rw [← hm]; exact length_used hp))
    (total_nn _ _ _ _ _ (fun _ _ => route_nn _ _ _ _ _)))

end Bulk.Ribbon
