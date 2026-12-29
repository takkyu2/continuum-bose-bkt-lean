module

public import Bulk.RibbonFlow

/-! # Integrate all interior legs of an open chain, including the returning case -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  {π : Perm ι} {k : ℕ} {P : Finset ι} {i : ι}

omit [DecidableEq ι] in
lemma step_first (π : Perm ι) (i : ι) (a : ℕ) :
    step π (π i) a = step π i (a+1) := by
  rw [← show step π i 1 = π i by simp,← step_add,add_comm]

lemma arc_next (π : Perm ι) (i : ι) (k : ℕ) :
    arc π (k+1) i = insert (π i) (arc π k (π i)) := by
  ext j
  simp only [arc_mem,mem_insert]
  constructor
  · rintro ⟨a,ha,hb,rfl⟩
    cases a with
    | zero => omega
    | succ a =>
      rcases Nat.eq_zero_or_pos a with h|h
      · left; simp [h]
      exact .inr ⟨a,h,by omega,step_first _ _ _⟩
  rintro (rfl|⟨a,ha,hb,rfl⟩)
  · exact ⟨1,by omega,by omega,by simp⟩
  exact ⟨a+1,by omega,by omega,(step_first _ _ _).symm⟩

lemma advance (h : i ∈ active π P (k+1)) : π i ∈ active π {π i} k := by
  rw [active_mem,disjoint_left]
  refine ⟨by simp,?_⟩
  rintro x hx hx'
  obtain rfl := mem_singleton.mp hx'
  obtain ⟨a,ha,hb,he⟩ := arc_mem.mp hx
  have he' : step π i (a+1) = step π i 1 := by rw [← step_first,he]; simp
  have := (unique h h (by omega) (by omega) he').2
  omega

lemma start_out (h : i ∈ active π P k) : i ∉ arc π k i :=
  fun e => disjoint_left.mp (active_mem.mp h).2 e (active_sub _ _ _ h)

lemma source_arm (h : i ∈ active π P (k+1)) (u : ℝ≥0) (X : ι → S) :
    route G π (clock u {i}) (sources π (k+1) i) X =
      G.link u (X i) (X (π i)) * route G π (clock 0 {π i}) (sources π k (π i)) X := by
  have hs := start_out h
  rw [route,sources,prod_insert hs,arc_next]
  rw [show clock u {i} i = u by simp [clock]]
  rw [arc_next] at hs
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun e => hs (e ▸ hj)
  simp [clock,hji]

variable [Fintype ι]

lemma fresh_arm (h : i ∈ active π P k) (u : ℝ≥0) (X : ι → S) :
    fresh G.law (arc π k i) (route G π (clock u {i}) (sources π k i)) X =
      G.link (u+k) (X i) (X (step π i (k+1))) := by
  induction k generalizing i P X u with
  | zero =>
    simp [fresh,reset,arc,sources,route,clock]
  | succ k ih =>
    have he : i ∉ arc π (k+1) i := start_out h
    rw [arc_next] at he
    have hh := advance h
    have hc := start_out hh
    have ha : away (arc π k (π i)) (fun Y => G.link u (Y i) (Y (π i))) := by
      intro Y Z
      dsimp only
      rw [reset_out (show i ∉ arc π k (π i) from fun e => he (mem_insert_of_mem e)),
        reset_out hc]
    have ht : step π i (k+2) ≠ π i := by
      intro e
      have hb : π i ∈ arc π (k+1) i := by rw [arc_next]; simp
      exact endpoint_out h h (e.symm ▸ hb)
    have hi : i ≠ π i := fun e => he (mem_insert.mpr (.inl e))
    let F := route G π (clock u {i}) (sources π (k+1) i)
    have hf : Nice F := nice_route _ _ _ _
    have hu : arc π (k+1) i = {π i} ∪ arc π k (π i) := by simp [arc_next]
    rw [hu,fresh_union G.law _ _ hf,fresh_one G.law _ (fresh_nice _ _ hf)]
    have hx (Y : ι → S) : fresh G.law (arc π k (π i)) F Y =
        G.link u (Y i) (Y (π i)) * G.link (k:ℝ≥0) (Y (π i)) (Y (step π i (k+2))) := by
      have heq := funext (source_arm G h u)
      unfold F
      rw [heq,fresh_right G.law ha,ih hh,zero_add,step_first]
    simp_rw [hx,Function.update_of_ne hi,Function.update_self,Function.update_of_ne ht]
    rw [G.join,Nat.cast_succ,add_assoc]

end Bulk.Ribbon
