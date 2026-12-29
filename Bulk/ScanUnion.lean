module

public import Bulk.ScanReserve
public import Bulk.ScanBoxes
public import Bulk.Environment
public import Bulk.EnvironmentGood

/-! # A simultaneous union bound including the two arm tests -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

theorem not_plentiful_le {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {q q' : ℝ}
    (Hunion : ∀ {v : Space → ℝ≥0∞} (_ : IsRepulsive v) {L T : ℝ} (_ : 0 < L) (_ : 0 < T)
      (m n j k : ℕ) [NeZero k] (E : Environment.Kind ⊕ Bool → (Fin 3 → ZMod k) → Set (Legs n j)),
      (∀ t y, MeasurableSet (E t y)) →
      (∀ t (U : Finset (Fin 3 → ZMod k)), U.Nonempty →
        gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
          ENNReal.ofReal (q' ^ U.card)) →
      ∀ (V : Finset (Fin 3 → ZMod k)) (G : Legs n j → Prop),
        (∀ w, G w → ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear 200 {x}, w ∈ E t y) →
        gridMean v L T m (fun w : Legs n j => if G w then 1 else 0) ≤ ENNReal.ofReal (q ^ V.card))
    {ρ L T ζ₀ ζ ν c C a₀ D h g : ℝ} {m k n j j' : ℕ} [NeZero k] (hL : 0 < L) (hT : 0 < T)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hj : 2 * (j' + 1) ≤ j)
    (hlong : IsRareTest L h g {w : Fin (j' + 1 + 1) → Space | IsLong (D * √((j' + 1) * h)) w})
    (h₁ : ∀ (U : Finset (Fin 3 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < c * (ρ * (L / k) ^ 3)
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₂ : ∀ (U : Finset (Fin 3 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, C * (ρ * (L / k) ^ 3) < (Finset.univ.filter fun i => boxOf L k (w i a) = b).card
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₃ : ∀ (U : Finset (Fin 3 → ZMod k)), U.Nonempty → ∀ (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 3) < (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
        ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ₀).card
          then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₄ : ∀ (U : Finset (Fin 3 → ZMod k)), U.Nonempty → ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j),
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, a₀ * (ρ * (L / k) ^ 3) ≤ Environment.visitors L 150
        {w : Fin (j' + 1 + 1) → Space | IsLong (D * √((j' + 1) * h)) w}
          (fun i => Environment.armAt a ha (w i)) y then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (f : Fee L (j'+1)) (A : ℝ)
    (h₅ : ∀ (U : Finset (Box k)), U.Nonempty → ∀ t, t+(j'+1) ≤ j →
      gridMean v L T m (fun w : Legs n j =>
        if event f U A (a₀*(ρ*(L/k)^3)) (segment t (j'+1) w) then 1 else 0) ≤
          ENNReal.ofReal (q' ^ U.card))
    (hres : ∀ (P Q : Fin n → Fin (j' + 1) → Space) (b : Fin n → Space) (x : Fin 3 → ZMod k),
      IsGoodEnvironment ρ L ζ₀ c C a₀ D h P Q b x →
      ((failed f A (extend P (fun l => Q l 0)) x).card : ℝ) ≤ a₀*(ρ*(L/k)^3) →
      ((failed f A (extend Q b) x).card : ℝ) ≤ a₀*(ρ*(L/k)^3) →
        Plentiful v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m P Q b x) (V : Finset (Fin 3 → ZMod k)) :
    gridMean v L T m (fun w : Legs n j => if ∀ x ∈ V,
      ¬Plentiful v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
      ENNReal.ofReal (q ^ V.card) := by
  have hE := Environment.measurableSet_failure (n := n) L (ζ₀) (c * (ρ * (L / k) ^ 3))
    (C * (ρ * (L / k) ^ 3)) (a₀ * (ρ * (L / k) ^ 3)) (k := k) hj hlong.measurable
  have hU := fun t (U : Finset (Fin 3 → ZMod k)) (hU : U.Nonempty) =>
    Environment.gridMean_failure_le hj (h₁ U) (h₂ U) (h₃ U hU) (h₄ U hU) t
  let E : Environment.Kind ⊕ Bool → Box k → Set (Legs n j) :=
    Sum.elim (Environment.failure L ζ₀ (c * (ρ * (L / k) ^ 3))
      (C * (ρ * (L / k) ^ 3)) (a₀ * (ρ * (L / k) ^ 3)) hj
      {w | IsLong (D * √((j' + 1) * h)) w}) fun e y => {w | a₀*(ρ*(L/k)^3) ≤
        (failed f A (segment (Environment.armStart j' e) (j'+1) w) y).card}
  have hE' (t) (y) : MeasurableSet (E t y) := by
    cases t with
    | inl t => exact hE t y
    | inr e => exact measurableSet_le measurable_const ((meas_failed f A y).comp
        (meas_segment (Environment.armStart j' e)))
  have hU' (t) (U : Finset (Box k)) (hu : U.Nonempty) :
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
        ENNReal.ofReal (q' ^ U.card) := by
    cases t with
    | inl t => exact hU t U hu
    | inr e =>
      refine le_trans ?_ (h₅ U hu _ (Environment.armStart_le hj e))
      exact Environment.gridMean_if_le fun _ hw => hw
  have hmain := Hunion hv hL hT m n j k E hE' hU' V
    (fun w => ∀ x ∈ V, ¬Plentiful v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m (fun i => firstArm hj (w i))
      (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x) (by
      intro w hw x hx
      by_contra! hno
      have hgood := Environment.isGoodEnvironment_of_no_failure
        (ζ:=ζ₀) (c:=c) (C:=C) (a₀:=a₀) (ρ:=ρ) (L:=L) (D:=D) (h:=h)
        hj w x (fun t => hno (.inl t))
      have hcost (e : Bool) :
          ((failed f A (fun i => Environment.armAt _ (Environment.armStart_le hj e) (w i)) x).card : ℝ) ≤
            a₀*(ρ*(L/k)^3) := by
        have he : (fun i => Environment.armAt _ (Environment.armStart_le hj e) (w i)) =
            segment (Environment.armStart j' e) (j'+1) w := by
          funext i u
          unfold Environment.armAt RareArms.segment
          have hm := Environment.armStart_le hj e
          apply congrArg (w i)
          exact Fin.ext (by simp only [min_eq_left (show Environment.armStart j' e + u.val ≤ j by omega)])
        rw [he]
        exact (not_le.mp (hno (.inr e) x (Reserve.self_mem_boxNear 200 x))).le
      apply hw x hx
      refine hres _ _ _ _ hgood ?_ ?_
      · unfold extend
        simp_rw [Environment.withEnd_first]
        exact hcost false
      · unfold extend
        simp_rw [Environment.withEnd_second]
        exact hcost true)
  exact le_trans (Environment.gridMean_if_le fun w hw => hw) hmain

end Bulk.Scan
