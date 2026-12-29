module

public import Bulk.DenseScale
public import Bulk.ThickRatio
public import Bulk.LocalRequirement

/-! # The two regimes of the finite-volume argument -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open MeasureTheory Classical
open scoped ENNReal

variable [ThermalWindow]

/-- The short support radius condition and a concentrated test are two
independently verifiable alternatives on the pair potential. -/
inductive Kind (Θ : ℝ)
  | profile (p : Profile) (active : Local.near p.shape Θ)
  | concentrated (ω : ℝ) (pos : 0 < ω)

class Regime where
  kind : Kind ThermalWindow.upper

def accepts {Θ : ℝ} (κ : Kind Θ) (v : Space → ℝ≥0∞) (ρ : ℝ) (m : ℕ) : Prop :=
  match κ with
  | .profile p _ => v = @softCore p ρ ∧ 1 ≤ m
  | .concentrated ω _ => Dense.KernelTest v ρ ω m

structure Matter [Regime] (ρ : ℝ) (m : ℕ) where
  core : Space → ℝ≥0∞
  cond : accepts Regime.kind core ρ m

@[instance_reducible] def mild [p : Profile] [Local.Access] : Regime := ⟨.profile p Local.Access.supported⟩

@[instance_reducible] def narrow {ω : ℝ} (hw : 0 < ω) : Regime := ⟨.concentrated ω hw⟩

def mildGas [Profile] [Local.Access] (ρ : ℝ) {m : ℕ} (hm : 1 ≤ m) : @Matter _ mild ρ m :=
  letI : Regime := mild
  ⟨softCore ρ,rfl,hm⟩

def narrowGas {ω ρ : ℝ} (hw : 0 < ω) {v : Space → ℝ≥0∞} {m : ℕ} (h : Dense.KernelTest v ρ ω m) :
    @Matter _ (narrow hw) ρ m :=
  letI : Regime := narrow hw
  ⟨v,h⟩

namespace Matter

variable [κ : Regime] {ρ : ℝ} {m : ℕ}

lemma spec (x : Matter ρ m) (hρ : 0 < ρ) : 1 ≤ m ∧ IsRepulsive x.core ∧
    (∀ z, 1 < ‖z‖ → x.core z = 0) ∧ strength x.core ≤ 16/ρ := by
  rcases κ with ⟨κ⟩
  cases κ with
  | profile p hp =>
    rcases x with ⟨v,h⟩
    obtain ⟨rfl,hm⟩ := (show v = @softCore p ρ ∧ 1 ≤ m from h)
    letI : Profile := p
    exact ⟨hm,Soft.repulsive hρ,Soft.range_core ρ,Soft.strength_core hρ⟩
  | concentrated ω hw =>
    letI : Regime := narrow hw
    have h : Dense.KernelTest x.core ρ ω m := x.cond
    exact ⟨h.cut,h.rep,h.outside,h.total⟩

lemma rep (x : Matter ρ m) (hρ : 0 < ρ) : IsRepulsive x.core := (x.spec hρ).2.1

lemma reach (x : Matter ρ m) (hρ : 0 < ρ) : ∀ z, 1 < ‖z‖ → x.core z = 0 :=
  (x.spec hρ).2.2.1

lemma total (x : Matter ρ m) (hρ : 0 < ρ) : strength x.core ≤ 16/ρ := (x.spec hρ).2.2.2

end Matter

end Bulk
