module

public import Bulk.RelayGeometry
public import Bulk.RelayTail

/-! # Inserting the planar estimates in two copies of the layer decomposition -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Bulk.Cubic Layers

variable {n M j : ℕ} [NeZero n] {c q : ℝ}

abbrev Charge (n : ℕ) := Vertex n → ℤ
abbrev Bank (n M : ℕ) := Index n → Planar.Coins n M

def pin (x : Vertex n) : Charge n := Pi.single x 1

def onePlane (M : ℕ) (m : Mask n) (l : Layer n) (u : Planar.Coins n M) :=
  Planar.divergence (Planar.current (restrict m l) u)

def field (M : ℕ) (m : Mask n) (i : Index n) (u : Planar.Coins n M) :=
  extend i.2 (onePlane M m i.2 u)

def Good (M : ℕ) (c : ℝ) (j : ℕ) (b : Bool) (l : Layer n) (x y : Planar.Vertex n)
    (m : Mask n) :=
  Can (total (field M m)) {(b,l)} (pin (site l x) - pin (site l y)) (fare c j)

def planarInput (n : ℕ) [NeZero n] (M : ℕ) (c q : ℝ) :=
  ∀ (ν : Measure (Planar.Mask n)) [IsProbabilityMeasure ν], Planar.ErasureBound q ν →
    ∀ x y : Planar.Vertex n, 2*c * (1 + (Planar.supDist x y : ℝ)) ^ (-(1/10:ℝ)) ≤
      ∫ m, Planar.currentAffinity M m x y ∂ν

theorem plane_overlap (M : ℕ) (m : Mask n) (l : Layer n) (x y : Planar.Vertex n) :
    Planar.currentAffinity M (restrict m l) x y =
      overlap (onePlane M m l) (Pi.single x 1 - Pi.single y 1) := by
  classical
  simp only [Planar.currentAffinity,overlap,onePlane,← add_sub_assoc,
    law,slice,av,Planar.divLaw,Planar.coinMean]
  rfl

theorem good_of_overlap (hc : 0 < c) (b : Bool) (l : Layer n) (x y : Planar.Vertex n)
    (hr : 1 + Planar.supDist x y ≤ 64 * 32^j)
    {m : Mask n} (he : c * (1 + (Planar.supDist x y : ℝ)) ^ (-(1/10:ℝ)) ≤
      Planar.currentAffinity M (restrict m l) x y) : Good M c j b l x y m := by
  rw [plane_overlap] at he
  obtain ⟨w,hw⟩ := overlap_match _ _ (by positivity) he
  have h := hw.map (extend l)
  have h1 : extend l ∘ (fun a => onePlane M m l a + (Pi.single x 1 - Pi.single y 1)) =
      (fun a => field M m (b,l) a + (pin (site l x) - pin (site l y))) := by
    funext a
    simp only [Function.comp_apply,← add_sub_assoc, field,pin,extend_delta]
  rw [h1] at h
  have h2 := fare_le hc (j := j) (r := 1 + (Planar.supDist x y : ℝ)) (by positivity)
    (by exact_mod_cast hr)
  exact can_single (f := field M m) (b,l) (u := w)
    ⟨h.pos,h.mass,fun d => (h.cost d).trans h2,h.move⟩

theorem detect_good (hc : 0 < c) (h : planarInput n M c q)
    (b : Bool) (l : Layer n) (x y : Planar.Vertex n)
    (hr : 1 + Planar.supDist x y ≤ 64 * 32^j) :
    Detect q l (Good M c j b l x y) := by
  intro ν hν he hbad
  have hm : Measurable (fun m : Mask n => restrict m l) := Measurable.of_discrete
  have : IsProbabilityMeasure (ν.map fun m => restrict m l) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hlow := h _ he x y
  rw [integral_map hm.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at hlow
  have hl : ∀ᵐ m ∂ν, Planar.currentAffinity M (restrict m l) x y ≤
      c * (1 + (Planar.supDist x y : ℝ)) ^ (-(1/10:ℝ)) :=
    hbad.mono fun m hm => (lt_of_not_ge fun h' => hm (good_of_overlap hc b l x y hr h')).le
  have ha := hlow.trans (integral_mono_ae (Integrable.of_finite ..) (integrable_const _) hl)
  rw [integral_const,probReal_univ,one_smul] at ha
  linarith [show 0 < c * (1 + (Planar.supDist x y : ℝ)) ^ (-(1/10:ℝ)) by positivity]

def bankEquiv (n M : ℕ) [NeZero n] : Bank n M ≃ Coins n (M+M) :=
  let a : Bank n M ≃ Coins n M × Coins n M :=
    { toFun := fun v => (pack n M (fun l => v (false,l)),pack n M (fun l => v (true,l)))
      invFun := fun v i => if i.1 then (pack n M).symm v.2 i.2 else (pack n M).symm v.1 i.2
      left_inv := by intro v; funext ⟨b,l⟩; cases b <;> simp
      right_inv := by intro v; ext <;> simp }
  a.trans (Groups.join n M M)

theorem total_bank (m : Mask n) (u : Bank n M) :
    total (field M m) u = divergence (current m (bankEquiv n M u)) := by
  simp only [total,Fintype.sum_prod_type,Fintype.sum_bool,bankEquiv,Equiv.trans_apply,
    Equiv.coe_fn_mk,Groups.current_join, Groups.div_add,divergence_pack]
  rw [add_comm]
  rfl

theorem cubic_overlap (m : Mask n) (x y : Vertex n) :
    currentAffinity M m x y = overlap (fun u : Coins n M => divergence (current m u))
      (pin x - pin y) := by
  classical
  simp only [currentAffinity,overlap,pin,← add_sub_assoc,law,slice,av,divLaw,coinMean]

theorem bank_lower (m : Mask n) (x y : Vertex n)
    (h : Can (total (field M m)) Set.univ (pin x - pin y) (ceiling c)) :
    1/(2 * ceiling c) ≤ currentAffinity (M+M) m x y := by
  obtain ⟨w,hw⟩ := h.to_match
  have h' := hw.equiv (bankEquiv n M).symm
  have he : total (field M m) ∘ (bankEquiv n M).symm =
      (fun u => divergence (current m u)) := by
    funext u
    rw [Function.comp_apply,total_bank,Equiv.apply_symm_apply]
  rw [show (fun u => total (field M m) u + (pin x - pin y)) ∘ (bankEquiv n M).symm =
    (fun u => divergence (current m u) + (pin x - pin y)) from
    funext (fun u => congrArg (· + (pin x - pin y)) (congrFun he u)),he] at h'
  rw [cubic_overlap]
  exact match_overlap _ _ (Real.exp_pos _) h'

end Bulk.Relay
