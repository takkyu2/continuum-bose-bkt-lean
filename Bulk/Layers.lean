module

public import Bulk.Coins
public import BoseGas2D.Gas.ChoiceCoins

/-!
# Independent coin families in intersecting planes

The two sorts of planes have disjoint edges even though they share
vertices. The divergence observable adds their charges at the shared
vertices. Observing only this sum cannot decrease the prediction error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open BoseGas2D

namespace Bulk.Layers
open Bulk.Cubic

/-- false for an xy plane, true for a zy plane. -/
abbrev Layer (n : ℕ) := Bool × ZMod n

variable {n M : ℕ}

def site (l : Layer n) (x : Planar.Vertex n) : Vertex n :=
  if l.1 then (l.2,x.2,x.1) else (x.1,x.2,l.2)

def project (l : Layer n) (x : Vertex n) : Planar.Vertex n :=
  if l.1 then (x.2.2,x.2.1) else (x.1,x.2.1)

@[simp] theorem project_site (l : Layer n) (x : Planar.Vertex n) :
    project l (site l x) = x := by
  simp [project, site]; split <;> rfl

theorem site_injective (l : Layer n) : Function.Injective (site l) :=
  Function.LeftInverse.injective (project_site l)

def axis (t : Bool) (d : Planar.Dir) : Dir :=
  match t,d with
  | false,.east => .east
  | false,.north => .north
  | true,.east => .up
  | true,.north => .along

def edge (l : Layer n) (e : Planar.Edge n) : Edge n :=
  (site l e.1, axis l.1 e.2)

def edges (n : ℕ) : (Layer n × Planar.Edge n) ≃ Edge n where
  toFun p := edge p.1 p.2
  invFun e :=
    match e with
    | ((x,y,z),.east) => ((false,z),(x,y),.east)
    | ((x,y,z),.north) => ((false,z),(x,y),.north)
    | ((x,y,z),.up) => ((true,x),(z,y),.east)
    | ((x,y,z),.along) => ((true,x),(z,y),.north)
  left_inv := by
    rintro ⟨⟨b,s⟩,⟨x,y⟩,d⟩
    cases b <;> cases d <;> rfl
  right_inv := by
    rintro ⟨⟨x,y,z⟩,d⟩
    cases d <;> rfl

theorem edge_injective (l : Layer n) : Function.Injective (edge l) := by
  intro e f h
  exact congrArg Prod.snd ((edges n).injective (show edges n (l,e) = edges n (l,f) from h))

@[simp] theorem target_edge (l : Layer n) (e : Planar.Edge n) :
    target (edge l e) = site l (Planar.target e) := by
  obtain ⟨b,s⟩ := l
  obtain ⟨⟨x,y⟩,d⟩ := e
  cases b <;> cases d <;> rfl

@[simp] theorem twist_edge (l : Layer n) (e : Planar.Edge n) :
    twist n (edge l e) = if l.1 then 0 else Planar.twist n e := by
  obtain ⟨b,s⟩ := l
  obtain ⟨⟨x,y⟩,d⟩ := e
  cases b <;> cases d <;> rfl

def restrict (m : Mask n) (l : Layer n) : Planar.Mask n := m ∘ edge l

def pack (n M : ℕ) : (Layer n → Planar.Coins n M) ≃ Coins n M where
  toFun f e := f ((edges n).symm e).1 ((edges n).symm e).2
  invFun c l e := c (edges n (l,e))
  left_inv f := by funext l e; simp
  right_inv c := by funext e; simp

theorem current_edge (m : Mask n) (f : Layer n → Planar.Coins n M) (l : Layer n)
    (e : Planar.Edge n) :
    current m (pack n M f) (edge l e) = Planar.current (restrict m l) (f l) e := by
  have he : (edges n).symm (edge l e) = (l,e) := (edges n).symm_apply_apply (l,e)
  simp only [current, Planar.current, restrict, Function.comp_apply, pack, Equiv.coe_fn_mk, he]
  rfl

def extend (l : Layer n) (d : Planar.Vertex n → ℤ) (x : Vertex n) : ℤ :=
  if site l (project l x) = x then d (project l x) else 0

theorem extend_site (l : Layer n) (d : Planar.Vertex n → ℤ) (y : Planar.Vertex n) :
    extend l d (site l y) = d y := by simp [extend]

theorem extend_delta (l : Layer n) (d : Planar.Vertex n → ℤ) (a b : Planar.Vertex n) :
    extend l (d + Pi.single a 1 - Pi.single b 1) =
      extend l d + Pi.single (site l a) 1 - Pi.single (site l b) 1 := by
  funext x
  by_cases hx : site l (project l x) = x
  · have h (y : Planar.Vertex n) : site l y = x ↔ y = project l x :=
      ⟨fun h => by simp [← h], fun h => by rw [h,hx]⟩
    have hh (y : Planar.Vertex n) : x = site l y ↔ project l x = y :=
      (eq_comm.trans (h y)).trans eq_comm
    simp [extend,hx,Pi.single_apply,hh]
  · have h (y : Planar.Vertex n) : x ≠ site l y := by
      intro e
      rw [e,project_site] at hx
      exact hx rfl
    simp [extend,hx,Pi.single_apply,h]

variable [NeZero n]

theorem divergence_pack (m : Mask n) (f : Layer n → Planar.Coins n M) :
    divergence (current m (pack n M f)) =
      ∑ l, extend l (Planar.divergence (Planar.current (restrict m l) (f l))) := by
  funext x
  rw [divergence, ← Equiv.sum_comp (edges n), Fintype.sum_prod_type]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  simp only [show ∀ l e, edges n (l,e) = edge l e from fun _ _ => rfl, target_edge,
    current_edge, show ∀ e, (edge l e).1 = site l e.1 from fun _ => rfl]
  by_cases hx : site l (project l x) = x
  · have h (y : Planar.Vertex n) : site l y = x ↔ y = project l x :=
      ⟨fun h => by simp [← h], fun h => by rw [h,hx]⟩
    simp only [extend,hx,ite_true,Planar.divergence,h]
  · have h (y : Planar.Vertex n) : site l y ≠ x := by
      rintro rfl
      simp at hx
    simp [extend,hx,h]

def flux (m : Mask n) (l : Layer n) (c : Planar.Coins n M) : ℝ :=
  if l.1 then 0 else Planar.currentTransport (Planar.current (restrict m l) c)

theorem transport_pack (m : Mask n) (f : Layer n → Planar.Coins n M) :
    currentTransport (current m (pack n M f)) = ∑ l, flux m l (f l) := by
  rw [currentTransport, ← Equiv.sum_comp (edges n), Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp only [show ∀ l e, edges n (l,e) = edge l e from fun _ _ => rfl, current_edge, twist_edge]
  cases hb : l.1 <;> simp [flux,hb,Planar.currentTransport]

end Bulk.Layers
