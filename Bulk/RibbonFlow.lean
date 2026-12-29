module

public import Bulk.RibbonRefresh
public import Bulk.RibbonZone

/-! # Integrating free links of variable durations -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped NNReal

/-- The time argument is the *additional* time on the outgoing link. -/
structure Flow (S : Type) [MeasurableSpace S] where
  law : Measure S
  prob : IsProbabilityMeasure law
  link : ℝ≥0 → S → S → ℝ
  nn : ∀ t x y, 0 ≤ link t x y
  nice : ∀ t, Nice (Function.uncurry (link t))
  join : ∀ t s x z, (∫ y, link t x y * link s y z ∂law) = link (t+s+1) x z
  close : ∀ t s, t ≤ s → (∫ x, link s x x ∂law) ≤ ∫ x, link t x x ∂law
  E : S → S → ℝ
  nonneg : ∀ x y, 0 ≤ E x y
  measurable : Measurable (Function.uncurry E)

attribute [instance] Flow.prob

variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)
  {π : Perm ι} {k : ℕ} {A B P : Finset ι} {e : ι × ι}

def route (π : Perm ι) (t : ι → ℝ≥0) (A : Finset ι) (X : ι → S) :=
  ∏ i ∈ A, G.link (t i) (X i) (X (π i))

omit [DecidableEq ι] in
lemma nice_route (π : Perm ι) (t : ι → ℝ≥0) (A : Finset ι) :
    Nice (route G π t A) :=
  Nice.prod A (F:=fun i (X : ι → S) => G.link (t i) (X i) (X (π i))) fun i _ =>
    (G.nice (t i)).comp (Y:=fun X : ι → S => (X i,X (π i))) (by fun_prop)

omit [DecidableEq ι] in
lemma route_nn (π : Perm ι) (t : ι → ℝ≥0) (A : Finset ι) (X : ι → S) :
    0 ≤ route G π t A X :=
  prod_nonneg fun _ _ => G.nn _ _ _

def clock (u : ℝ≥0) (A : Finset ι) (i : ι) := if i ∈ A then u else 0

omit [DecidableEq ι] in
lemma route_congr {D : Finset ι} {π' : Perm ι} {t s : ι → ℝ≥0} {X Y : ι → S}
    (he : A = D) (h : ∀ i ∈ A, π i = π' i ∧ t i = s i ∧ X i = Y i ∧ X (π i) = Y (π i)) :
    route G π t A X = route G π' s D Y := by
  subst D
  apply prod_congr rfl
  intro i hi
  obtain ⟨hp,ht,hx,hy⟩ := h _ hi
  rw [ht,hx,hy,hp]

lemma route_away {D : Finset ι} (hd : Disjoint A (zone π k D)) (t : ι → ℝ≥0) :
    away (middle π k D) (route G π t A) := by
  intro X Y
  refine route_congr G rfl fun i hi => ⟨rfl,rfl,reset_out ?_,reset_out ?_⟩
  · exact fun h => disjoint_left.mp hd hi (middle_zone _ _ _ h)
  exact fun h => disjoint_left.mp hd hi (zone_enters h)

lemma route_turn (he : ends e ⊆ active π P k) (ha : A ⊆ active π P k)
    (hs : Disjoint (ends e) A) (t : ι → ℝ≥0) (X : ι → S) :
    route G (turn π e) t (zone (turn π e) k A) X = route G π t (zone π k A) X := by
  rw [zone_turn he ha (.inr hs)]
  exact route_congr G rfl fun _ hi => ⟨turn_fix (fun h => disjoint_left.mp
    (zone_disjoint he ha hs) (sub_zone _ _ _ h) hi),rfl,rfl,rfl⟩

lemma clock_zone (ha : A ⊆ active π P k) (hb : B ⊆ active π P k)
    (hs : Disjoint A B) (u : ℝ≥0) (i : ι) (hi : i ∈ zone π k A) :
    clock u B i = 0 := by
  exact ite_eq_right (fun h => disjoint_left.mp (zone_disjoint ha hb hs) hi (sub_zone _ _ _ h))

end Bulk.Ribbon
