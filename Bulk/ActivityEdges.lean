module

public import Bulk.ActivityNet
public import Bulk.ActivityUpdate

/-! # Inserting a new vertex into the product of pair weights -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

variable (M : Net ι Ω) {f : ι → Ω → ℝ} {i : ι} {U : Finset ι}

lemma Net.inside_insert (U : Finset ι) (i : ι) :
    M.inside (insert i U) =
      M.inside U ∪ (U.filter (M.G.Adj i)).image (fun j => s(i,j)) := by
  ext e
  induction e with
  | _ j k =>
    have he (V : Finset ι) : s(j,k) ∈ M.inside V ↔ M.G.Adj j k ∧ j ∈ V ∧ k ∈ V := by
      rw [Net.inside,mem_inside,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      simp only [Sym2.mem_iff]
      grind
    rw [he,Finset.mem_union,he,Finset.mem_image]
    simp only [Finset.mem_filter,Finset.mem_insert,Sym2.eq_iff]
    have ha (i j : ι) (h : M.G.Adj i j) : M.G.Adj j i ∧ i ≠ j := ⟨h.symm,h.ne⟩
    grind

lemma Net.product (hi : i ∉ U) (y : ι → Ω) (x : Ω) :
    M.density f (insert i U) (Function.update y i x) =
      f i x * M.density (M.add f i x) U y := by
  let t := Function.update y i x
  have he (j : ι) (hj : j ∈ U) : t j = y j :=
    Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
  have hd : Disjoint (M.inside U) ((U.filter (M.G.Adj i)).image (fun j => s(i,j))) := by
    refine Finset.disjoint_left.mpr ?_
    intro e h1 h2
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h2
    exact hi ((mem_inside.mp h1).2 i (by simp))
  have hu : ∏ j ∈ U, f j (t j) = ∏ j ∈ U, f j (y j) :=
    Finset.prod_congr rfl fun j hj => by rw [he j hj]
  have hv : ∏ e ∈ M.inside U, (1-M.d e t) = ∏ e ∈ M.inside U, (1-M.d e y) :=
    Finset.prod_congr rfl fun e h => congrArg (1-·) (M.dep e fun j hj =>
      he j ((mem_inside.mp h).2 j hj))
  have hi' : Set.InjOn (fun j => s(i,j)) (↑(U.filter (M.G.Adj i))) := by
    intro j _ k _ h
    rw [Sym2.eq_iff] at h
    grind
  have hr : ∏ j ∈ U.filter (M.G.Adj i), (1-M.d s(i,j) t) = ∏ j ∈ U, M.w i x j (y j) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hm := M.factor i j t
    rw [he j hj,show t i = x from Function.update_self _ _ _] at hm
    exact hm.symm
  change M.density f (insert i U) t = _
  rw [density,density,Finset.prod_insert hi,show t i = x from Function.update_self _ _ _,
    hu,M.inside_insert,Finset.prod_union hd,hv,Finset.prod_image hi',hr]
  simp only [Net.add, Finset.prod_mul_distrib]
  ring

lemma Net.step (hf : Test f) (hi : i ∉ U) :
    Integrable (fun x => f i x * M.Z (M.add f i x) U) (M.μ i) ∧
    M.Z f (insert i U) = ∫ x, f i x * M.Z (M.add f i x) U ∂M.μ i := by
  have h := update_integral M.μ i (M.meas hf (insert i U)) (M.integrable hf (insert i U))
  simp_rw [M.product hi,integral_const_mul] at h
  exact h

end Bulk.Activity
