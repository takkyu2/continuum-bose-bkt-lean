module

public import Bulk.TurnTest
public import Bulk.TurnArea

/-! # Integrating the middle point gives a two-sided minorization -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


def accepts (X : Par) (G T : Finset (Fin n)) (A y : Fin n → Space) (ω : Inner (Fin n) j)
    (i : Fin n) (z : Point) := covers X.s z (left X G T A y ω i)

def reaches (X : Par) (G : Finset (Fin n)) (y : Fin n → Space) (ω : Inner (Fin n) j)
    (e : Space) (z : Point) := covers X.s z (right X G y ω e)

def single (X : Par) (G T : Finset (Fin n)) (A y : Fin n → Space) (ω : Inner (Fin n) j)
    (i : Fin n) (e : Space) :=
  ∫⁻ z, law X G T A (fun _ => e) y ω i z

lemma Good.pos (h : Good X H j) : 0 < fraction X := by
  unfold fraction; have := h.lam;positivity

lemma Good.single_le (h : Good X H j) (i : Fin n) (e : Space) : single X G T A y ω i e ≤ 1 :=
  lintegral_law_le h.toScales i

lemma Good.single_ge (h : Good X H j) (i : Fin n) (e : Space) {z : Point}
    (ha : accepts X G T A y ω i z) (hb : reaches X G y ω e z) :
    ENNReal.ofReal (4 * fraction X) ≤ single X G T A y ω i e := by
  refine le_trans (ENNReal.ofReal_le_ofReal
    (show 4 * fraction X ≤ X.lam/2 by unfold fraction; linarith [min_le_left (X.lam/8) (1:ℝ)])) ?_
  exact covers.integral ha hb h.side h.lam fun x hx hy => (h.full_law i x).mpr ⟨hx,hy⟩

lemma law_measurable (hv : Measurable X.v) (i : Fin n) :
    Measurable (law X G T A B y ω i) :=
  measurable_law hv (A := fun _ => A) (b := fun _ => B) (y := fun _ => y) (ω := fun _ => ω)
    measurable_const measurable_const measurable_const measurable_const measurable_id G T i

lemma Good.cover_both (h : Good X H j) (hv : Measurable X.v) (i : Fin n) (z : Point)
    (ha : ENNReal.ofReal ((1-X.ν) * X.s^3) ≤
      volume {u | u ∈ planeBox X.s (loc z) ∧
        ENNReal.ofReal (X.lam / X.s^3) ≤ law X G T A B y ω i u}) :
    accepts X G T A y ω i z ∧ reaches X G y ω (B i) z := by
  let S := {u | u ∈ planeBox X.s (loc z) ∧
    ENNReal.ofReal (X.lam / X.s^3) ≤ law X G T A B y ω i u}
  have hs : MeasurableSet S := (Choice.measurableSet_planeBox _ _).inter
    (measurableSet_le measurable_const (law_measurable hv i))
  rw [h.area] at ha
  refine ⟨⟨S,fun _ hx => hx.1,hs,ha,?_⟩,⟨S,fun _ hx => hx.1,hs,ha,?_⟩⟩
  · exact fun x hx => ((h.full_law i x).mp hx.2).1
  · exact fun x hx => ((h.full_law i x).mp hx.2).2

lemma step_eq (z : Point) (d : Way) :
    ∃ (e : Bulk.Cubic.Dir) (t : Bool), loc (target z d) = loc z + cellStep e t := by
  rcases d with _|(_|_|_)
  · exact ⟨.east,false,by simp [target,cellStep]⟩
  · exact ⟨.east,true,by ext i;fin_cases i <;> simp [target,loc,step,atLine,cellStep]⟩
  · exact ⟨.north,true,by ext i;fin_cases i <;> simp [target,loc,step,atLine,cellStep]⟩
  · exact ⟨.up,true,by ext i;fin_cases i <;> simp [target,loc,step,atLine,cellStep]⟩

end Bulk.Turn
