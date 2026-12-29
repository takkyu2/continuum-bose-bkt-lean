module

public import Bulk.TurnCells
public import Bulk.SurviveSum

/-! # The two halves of the eligibility test are independent of the matching -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


def fraction (X : Par) := min (X.lam / 8) 1

def rate (X : Par) := if X.r₀ = -1 then fraction X else fraction X / 8

def loss (H ζ : ℝ) := (4*Real.pi*(1/H))^(-(3/2:ℝ)) * (64*ζ^3)

/-- For a positive separation threshold, the exclusion cost of one more
middle point is small even after summing over its possible neighbors. -/
structure Room (X : Par) (H : ℝ) : Prop where
  side : 1 ≤ X.s
  wide : 20*X.s < X.L
  positive : 0 < X.r₀
  small : X.r₀ ≤ 1
  cost : X.K * loss H X.r₀ ≤ 2 * (fraction X / 8)

structure Good (X : Par) (H : ℝ) (j : ℕ) : Prop extends Scales X H j where
  guard : X.r₀ = -1 ∨ Room X H
  area : X.ν = 1/4

lemma Good.lam (h : Good X H j) : 0 < X.lam := by
  rw [h.lam_eq]
  exact lowerConst_pos h.bound

def startTest (X : Par) (G : Finset (Fin n)) (A : Fin n → Space) (y : Fin n → Space) (ω : Inner (Fin n) j)
    (i : Fin n) (z : Space) :=
  (∀ k ∈ Gᶜ, X.r₀ < torusNorm X.L (z - y k)) ∧
    ‖z - A i‖ ≤ 6 * X.s ∧
    ENNReal.ofReal (heat ((j+1)*X.h) (z - A i) / 2) ≤
      armKernel X.v X.L X.h X.m X.s Gᶜ (fstArm A ω) (A i) z

def left (X : Par) (G T : Finset (Fin n)) (A y : Fin n → Space) (ω : Inner (Fin n) j)
    (i : Fin n) (z : Space) :=
  startTest X G A y ω i z ∧ ∀ k ∈ T, X.r₀ < torusNorm X.L (z - y k)

def right (X : Par) (G : Finset (Fin n)) (y : Fin n → Space) (ω : Inner (Fin n) j)
    (e z : Space) :=
  ‖e - z‖ ≤ 6 * X.s ∧
    ENNReal.ofReal (heat ((j+1)*X.h) (e - z) / 2) ≤
      armKernel X.v X.L X.h X.m X.s Gᶜ (sndArm y ω) z e

lemma Good.tested (h : Good X H j) (i : Fin n) (z : Space) :
    Tested X G A B y ω i z ↔ startTest X G A y ω i z ∧ right X G y ω (B i) z := by
  constructor
  · exact fun he => ⟨⟨he.separated,he.near_start,he.first⟩,he.near_end,he.second⟩
  · rintro ⟨⟨ht,ha,hb⟩,hc,hd⟩
    exact ⟨ha,hc,ht,hb,hd⟩

lemma Good.full_law (h : Good X H j) (i : Fin n) (z : Space) :
    ENNReal.ofReal (X.lam / X.s^3) ≤ law X G T A B y ω i z ↔
      left X G T A y ω i z ∧ right X G y ω (B i) z := by
  constructor
  · intro he
    by_contra hn
    have ha := h.lam
    have hb := h.side
    have ht := ENNReal.ofReal_pos.mpr (by positivity : 0 < X.lam / X.s^3)
    rw [law,ite_eq_right (fun ht => hn ⟨⟨((h.tested i z).mp ht.1).1,ht.2⟩,
      ((h.tested i z).mp ht.1).2⟩)] at he
    exact ht.not_ge he
  · exact fun he => lam_le_law h.toScales ((h.tested i z).mpr ⟨he.1.1,he.2⟩) he.1.2

lemma law_end (h : Good X H j) (i : Fin n) :
    law X G T A B y ω i = law X G T A (fun _ => B i) y ω i := by
  funext z
  unfold law
  simp only [h.tested,armPair]

end Bulk.Turn
