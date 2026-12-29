module

public import Bulk.BatchJoint
public import Bulk.RotorIntegral

/-! # Profiles in a fiber of the joint distribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {X : Type} [MeasureSpace X] {R : X → X → Prop} {d s o : X → ℝ}
    {z : Space} {u n m : ℕ} {p q H A : ℝ} {F : X → ℝ → ℝ} {f g : ℝ → ℝ}
variable {Y : Type} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {S : Y → Y → Prop} {w : X → Y → ℝ} {e t : Y → ℝ}
    {G : X × Y → ℝ → ℝ} {v : ℕ}

def joined (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) : Prop :=
  (R a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ S a.2 b.2)

def fiber (G : X × Y → ℝ → ℝ) (t : Y → ℝ) (x : X) (y : Y) (a : ℝ) := G (x,y) (a+t y)

def summary (G : X × Y → ℝ → ℝ) (t e : Y → ℝ) (w : X → Y → ℝ) (q : ℝ)
    (x : X) (a : ℝ) :=
  if Batch.total e w x = 0 then 1
  else curve (right e w x) (fiber G t x) a / (q * Batch.total e w x)

omit [SFinite (volume : Measure Y)] in
lemma right_weight (hw : Cross R w) (he : Weight e) (x : X) : Weight (right e w x) :=
  ⟨he.meas.mul (hw.meas.comp (measurable_const.prodMk measurable_id)),
    fun y => mul_nonneg (he.nn y) (hw.nn _ _),
    integrable_product he (s:=w x) (hw.meas.comp (measurable_const.prodMk measurable_id))
      (hw.nn x) (hw.le x)⟩

omit [SFinite (volume : Measure Y)] in
lemma left_weight (hw : Cross R w) (hd : Weight d) (y : Y) : Weight (left d w y) :=
  ⟨hd.meas.mul (hw.meas.comp (measurable_id.prodMk measurable_const)),
    fun x => mul_nonneg (hd.nn x) (hw.nn _ _),
    integrable_product hd (s:=fun x => w x y) (hw.meas.comp (measurable_id.prodMk measurable_const))
      (fun _ => hw.nn _ _) (fun _ => hw.le _ _)⟩

omit [SFinite (volume : Measure Y)] in
lemma fiber_bounds (hG : Bounded H G) (ht : Measurable t) (x : X) :
    Bounded H (fiber G t x) := by
  have h : Bounded H (fun y => G (x,y)) :=
    ⟨hG.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),
      fun _ _ => hG.nn _ _,fun _ _ => hG.le _ _⟩
  exact h.translate ht

omit [SFinite (volume : Measure Y)] in
lemma fiber_test (hG : Family z (u+v) (joined R S) (joint d e w) G)
    (hH : 0 ≤ H) (hb : Bounded H G) (ht : Measurable t) {x : X} (hx : d x ≠ 0) (a : ℝ) :
    Family z v S (right e w x) (fun y r => fan z u (fiber G t x y) (a+r-t y)) := by
  have h := (fiber_bounds hb ht x).fan z u
  refine ⟨h.meas.comp (measurable_fst.prodMk
    ((measurable_snd.const_add a).sub (ht.comp measurable_fst))),?_,
    fun _ _ => h.nn _ _,⟨H,hH,
      fun _ _ => h.le _ _⟩,?_⟩
  · intro y y' hy
    funext r
    unfold fiber
    simp only [fan_translate,sub_add_cancel]
    rw [hG.still (x,y) (x,y') (Or.inr ⟨rfl,hy⟩)]
  intro y hy b
  unfold fiber
  simp only [fan_translate,sub_add_cancel]
  have he := hG.floor (x,y) (mul_ne_zero hx hy) (b+a)
  rw [add_comm u v,fan_add] at he
  simp only [add_comm a,fan_translate]
  exact he

end Bulk.Roll
