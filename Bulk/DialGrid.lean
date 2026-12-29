module

public import Bulk.DialPhase

/-! # Periodic vertices and integer representatives -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}


lemma index_mem (v : Vertex g) : Rail.index v ∈ region g 1 := by
  let i : Cell g := (⟨_,ZMod.val_lt v.1⟩,⟨_,ZMod.val_lt v.2.1⟩,⟨_,ZMod.val_lt v.2.2⟩)
  have h : child (0:Point) i = Rail.index v := by simp [child,i,Rail.index]
  exact mem_biUnion.mpr ⟨_,child_node _ i,mem_singleton.mpr h.symm⟩

lemma embed_index (v : Vertex g) : Turn.embed g (Rail.index v) = v := by
  simp [Turn.embed,Rail.index]

def code (u : Vertex g) (i : Fin 3) : ℤ := coord (Rail.index u) i

lemma code_eq (v : Vertex g) : Choice.boxClass g (code v) = v := by
  simp [Choice.boxClass,code,coord,Rail.index]

def site (P : ℝ) (v : Vertex g) := Avenue.center P (Rail.index v)

lemma site_shift (hs : 10*P*g = L) (e : Edge g) (b : Bool) :
    ∃ w, site P (Choice.endOf e b) - site P e.1 + period L w =
      period (10*P) (cellStep e.2 b) := by
  obtain ⟨w,hw⟩ := Choice.exists_eq_add_mul
    ((code_eq (Choice.endOf e b)).trans
      (Choice.boxClass_add_cellStep (e:=e) (code_eq e.1) b).symm)
  refine ⟨w,?_⟩
  ext i
  have h := congrArg (Int.cast (R:=ℝ)) (hw i)
  simp only [Pi.add_apply,code,Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
  simp only [site,Avenue.center,PiLp.add_apply,PiLp.sub_apply,period_apply,WithLp.ofLp_toLp]
  rw [← hs]
  linear_combination -10*P*h

end Bulk.Dial
