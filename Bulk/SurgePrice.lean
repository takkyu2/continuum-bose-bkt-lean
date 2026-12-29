module

public import Bulk.RouteToll

/-! # Positive multilinear upper bounds on faults, with the support tracked -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

abbrev Rule := (Finset Point → ℝ) →ₗ[ℝ] ℝ

def Localized (S : Finset Point) (L : Rule) :=
  ∀ u v : Finset Point → ℝ, (∀ T ⊆ S, u T ≤ v T) → L u ≤ L v

def test (X : Point → Prop) (T : Finset Point) := mark (∀ z ∈ T, X z)

def Rate (S : Finset Point) (p : ℝ) (f : (Point → Prop) → ℝ) (c : ℝ) :=
  (∀ X, 0 ≤ f X) ∧ ∃ L : Rule, Localized S L ∧
    (∀ X, f X ≤ L (test X)) ∧ L (fun T => p^T.card) ≤ c

variable {L H : Rule}

lemma Localized.nonneg (hl : Localized S L) {u : Finset Point → ℝ} (hu : ∀ T, 0 ≤ u T) :
    0 ≤ L u := (map_zero L).ge.trans (hl _ _ fun T _ => hu T)

lemma Rate.nonneg (h : Rate S p f c) (hp : 0 ≤ p) : 0 ≤ c := by
  obtain ⟨_,L,hl,_,he⟩ := h
  exact (hl.nonneg fun _ => pow_nonneg hp _).trans he

lemma Rate.inflate (h : Rate S p f c) (hS : S ⊆ T) (h' : c ≤ d)
    (hg : ∀ X, 0 ≤ g X) (he : ∀ X, g X ≤ f X) : Rate T p g d := by
  obtain ⟨_,L,hl,hf,hc⟩ := h
  exact ⟨hg,L,fun u v huv => hl _ _ (fun _ h => huv _ (h.trans hS)),
    fun X => (he X).trans (hf X),hc.trans h'⟩

lemma Rate.basic (h : T ⊆ S) (p : ℝ) : Rate S p (fun X => test X T) (p^T.card) := by
  let L : Rule := { toFun u := u T, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact ⟨fun _ => mark_nn _,L,fun _ _ hf => hf T h,fun _ => le_rfl,le_rfl⟩

lemma Rate.one (S : Finset Point) (p : ℝ) : Rate S p (fun _ => 1) 1 := by
  simpa [test] using Rate.basic (Finset.empty_subset S) p

lemma Rate.add (hf : Rate S p f c) (hg : Rate S p g d) :
    Rate S p (fun X => f X + g X) (c+d) := by
  obtain ⟨hn,L,hl,he,hc⟩ := hf
  obtain ⟨hm,H,hh,hi,hd⟩ := hg
  exact ⟨fun X => add_nonneg (hn X) (hm X),L+H,fun _ _ huv =>
    add_le_add (hl _ _ huv) (hh _ _ huv),
    fun X => add_le_add (he X) (hi X),add_le_add hc hd⟩

lemma Rate.scale (hf : Rate S p f c) (hd : 0 ≤ d) :
    Rate S p (fun X => d * f X) (d*c) := by
  obtain ⟨hn,L,hl,he,hc⟩ := hf
  exact ⟨fun X => mul_nonneg hd (hn X),d • L,fun _ _ huv =>
    mul_le_mul_of_nonneg_left (hl _ _ huv) hd,
    fun X => mul_le_mul_of_nonneg_left (he X) hd,mul_le_mul_of_nonneg_left hc hd⟩

lemma Rate.sum {α : Type*} {A : Finset α} {F : α → (Point → Prop) → ℝ} {u : α → ℝ}
    (h : ∀ a ∈ A, Rate S p (F a) (u a)) :
    Rate S p (fun X => ∑ a ∈ A, F a X) (∑ a ∈ A, u a) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => le_rfl,0,fun _ _ _ => le_rfl,fun _ => le_rfl,le_rfl⟩
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun _ h' => h _ (Finset.mem_insert_of_mem h')))

end Bulk.Surge
