module

public import Bulk.RouteRelabel

/-! # A finite symmetry of marked endpoint assignments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal

abbrev State (ι : Type) := Perm ι × (ι → Paint)

def move (α β : Perm ι) : Equiv.Perm (State ι) where
  toFun t := (β * t.1 * α,t.2 ∘ α)
  invFun t := (β⁻¹ * t.1 * α⁻¹,t.2 ∘ ⇑α⁻¹)
  left_inv t := by
    ext <;> simp [Function.comp_def]
  right_inv t := by
    ext <;> simp [Function.comp_def]

def Legal (X : ι → Point) (t : State ι) (α β : Perm ι) :=
  Keeps (send X t.2) α ∧ Keeps (receive X t.1 t.2) β

def Symmetric (X : ι → Point) (u : State ι → ℝ≥0∞) :=
  ∀ t α β, Legal X t α β → u t = u (move α β t)

def coin (X : ι → Point) (t : State ι) (α β : Perm ι) :=
  shuffle (send X t.2) α * shuffle (receive X t.1 t.2) β

variable {X : ι → Point} {t : State ι} {α β : Perm ι}

omit [Fintype ι] [DecidableEq ι] in
lemma legal_move : Legal X (move α β t) α β ↔ Legal X t α β := by
  constructor
  · rintro ⟨h,g⟩
    have h1 := send_eq h.inv
    have h2 := receive_eq h.inv g.inv
    change send X ((move α β)⁻¹ (move α β t)).2 = _ at h1
    change receive X ((move α β)⁻¹ (move α β t)).1 ((move α β)⁻¹ (move α β t)).2 = _ at h2
    simp at h1 h2
    unfold Legal
    rw [h1,h2]
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    change Keeps (send X (t.2 ∘ α)) α ∧ Keeps (receive X (β * t.1 * α) (t.2 ∘ α)) β
    rw [send_eq h,receive_eq h g]
    exact ⟨h,g⟩

lemma coin_nn (X : ι → Point) (t : State ι) (α β : Perm ι) : 0 ≤ coin X t α β :=
  mul_nonneg ((shuffle_unit _).nn _) ((shuffle_unit _).nn _)

lemma coin_sum (X : ι → Point) (t : State ι) : ∑ α, ∑ β, coin X t α β = 1 := by
  simp only [coin,← Finset.mul_sum,(shuffle_unit _).prob,mul_one]

lemma coin_zero (h : ¬Legal X t α β) : coin X t α β = 0 := by
  by_contra he
  exact h ⟨shuffle_ne (left_ne_zero_of_mul he),shuffle_ne (right_ne_zero_of_mul he)⟩

lemma stationary {u : State ι → ℝ≥0∞} (hu : Symmetric X u)
    (t : State ι) (α β : Perm ι) :
    u t * ENNReal.ofReal (coin X t α β) =
      u (move α β t) * ENNReal.ofReal (coin X (move α β t) α β) := by
  by_cases h : Legal X t α β
  · rw [hu t α β h]
    have he : coin X (move α β t) α β = coin X t α β := by
      change shuffle (send X (t.2 ∘ α)) α *
        shuffle (receive X (β * t.1 * α) (t.2 ∘ α)) β = _
      rw [send_eq h.1,receive_eq h.1 h.2]; rfl
    rw [he]
  · rw [coin_zero h,coin_zero (mt legal_move.mp h)]
    simp

end Bulk.Route
