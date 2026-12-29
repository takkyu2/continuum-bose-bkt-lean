module

public import Bulk.RelayAverage

/-! # Two changes of density realizing a shift with controlled second moments -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


abbrev Pair (X : Type*) := Bool → X → ℝ

section Pair
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def cross (u v : Pair X) (b : Bool) := av fun x => u b x * v b x

def blend (f : Y → Pair X) : Pair X := fun b x => av fun i => f i b x

def rev (u : Pair X) : Pair X := fun b => u (!b)

theorem cross_blend (f : Y → Pair X) (g : Z → Pair X) (b : Bool) :
    cross (blend f) (blend g) b = av (fun i => av fun j => cross (f i) (g j) b) := by
  simp only [cross, blend, ← av_mul]
  simp only [← mul_av]
  rw [av_comm]
  exact av_congr fun i => av_comm (fun x j => f i b x * g j b x)

end Pair

variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [AddCommGroup D]
variable {F : (I → A) → D} {s t : Set I} {d e : D} {w v : Pair (I → A)}

structure Holds (F : (I → A) → D) (s : Set I) (d : D) (w : Pair (I → A)) : Prop where
  pos : ∀ b x, 0 ≤ w b x
  mass : ∀ b, av (w b) = 1
  uses : ∀ b, Uses s (w b)
  move : ∀ (r : Set I) (h : (I → A) → ℝ), Disjoint s r → Uses r h → ∀ g : D → ℝ,
    av (fun x => w false x * h x * g (F x + d)) = av (fun x => w true x * h x * g (F x))

theorem identity (F : (I → A) → D) (s : Set I) : Holds F s 0 1 := by
  refine ⟨fun _ _ => zero_le_one,fun _ => av_const _,fun b _ _ _ => rfl,?_⟩
  intro r h _ _ g
  simp

theorem Holds.mono (hw : Holds F s d w) (hst : s ⊆ t) : Holds F t d w :=
  ⟨hw.pos,hw.mass,fun b => (hw.uses b).mono hst,
    fun r h htr => hw.move r h (htr.mono_left hst)⟩

theorem Holds.rev (hw : Holds F s d w) : Holds F s (-d) (Relay.rev w) := by
  refine ⟨fun _ => hw.pos _,fun _ => hw.mass _,fun _ => hw.uses _,?_⟩
  intro r h hsr hh g
  simpa only [Relay.rev,Bool.not_false,Bool.not_true,add_neg_cancel_right] using
    (hw.move r h hsr hh (fun y => g (y + -d))).symm

theorem Holds.shift (hw : Holds F s d w) (g : D → ℝ) :
    av (fun x => w false x * g (F x + d)) = av (fun x => w true x * g (F x)) := by
  simpa only [mul_one] using
    hw.move ∅ (fun _ => 1) (by simp) (fun _ _ _ => rfl) g

theorem Holds.mul (hw : Holds F s d w) (hv : Holds F t e v) (hst : Disjoint s t) :
    Holds F (s ∪ t) (d + e) (w * v) := by
  refine ⟨fun b x => mul_nonneg (hw.pos b x) (hv.pos b x), fun b => ?_,
    fun b => (hw.uses b).union (hv.uses b),?_⟩
  · change av (fun x => w b x * v b x) = 1
    rw [(hw.uses b).indep (hv.uses b) hst, hw.mass,hv.mass,one_mul]
  intro r h hur hh g
  obtain ⟨hsr,htr⟩ := Set.disjoint_union_left.mp hur
  have h1 := hw.move (t ∪ r) _ (Set.disjoint_union_right.mpr ⟨hst,hsr⟩)
    ((hv.uses false).union hh) (fun y => g (y+e))
  have h2 := hv.move (s ∪ r) _ (Set.disjoint_union_right.mpr ⟨hst.symm,htr⟩)
    ((hw.uses true).union hh) g
  simp only [Pi.mul_apply,← mul_assoc,← add_assoc] at h1 h2 ⊢
  rw [h1]
  simp_rw [mul_comm (v _ _) (w _ _)] at h2
  exact h2

theorem holds_blend {Y : Type*} [Fintype Y] [Nonempty Y] {f : Y → Pair (I → A)}
    (h : ∀ i, Holds F s d (f i)) : Holds F s d (blend f) := by
  refine ⟨fun b x => av_nonneg fun i => (h i).pos b x,fun b => ?_,fun b x y eq => ?_,?_⟩
  · change av (fun x => av fun i => f i b x) = 1
    rw [av_comm]
    simp only [fun i => (h i).mass b,av_const]
  · exact av_congr fun i => (h i).uses b x y eq
  intro r u hsr hu g
  simp only [blend, ← av_mul]
  rw [av_comm, av_comm (fun x i => f i true x * u x * g (F x))]
  exact av_congr fun i => (h i).move r u hsr hu g

theorem Holds.cross_nonneg {s' : Set I} {d' : D} {w' : Pair (I → A)}
    (hw : Holds F s d w) (hw' : Holds F s' d' w') (b : Bool) : 0 ≤ cross w w' b :=
  av_nonneg fun x => mul_nonneg (hw.pos _ x) (hw'.pos _ x)

theorem Holds.cross_one (hw : Holds F s d w) (hv : Holds F t e v)
    (hst : Disjoint s t) (b : Bool) : cross w v b = 1 := by
  rw [cross,(hw.uses b).indep (hv.uses b) hst,hw.mass,hv.mass,one_mul]

theorem cross_mul {d' e' : D} {w' v' : Pair (I → A)}
    (hw : Holds F s d w) (hw' : Holds F s d' w') (hv : Holds F t e v) (hv' : Holds F t e' v')
    (hst : Disjoint s t) (b : Bool) :
    cross (w * v) (w' * v') b = cross w w' b * cross v v' b := by
  refine Eq.trans (av_congr (g := fun x => (w b x * w' b x) * (v b x * v' b x)) ?_)
    (((hw.uses b).mul (hw'.uses b)).indep ((hv.uses b).mul (hv'.uses b)) hst)
  intro x
  simp only [Pi.mul_apply]
  ring

end Bulk.Relay
