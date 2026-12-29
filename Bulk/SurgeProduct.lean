module

public import Bulk.SurgePrice

/-! # Multiplication on disjoint blocks preserves joint-probability estimates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

variable {L H : Rule}

lemma Localized.eq (hl : Localized S L) {u v : Finset Point → ℝ}
    (h : ∀ T ⊆ S, u T = v T) : L u = L v :=
  le_antisymm (hl _ _ fun T hT => (h T hT).le) (hl _ _ fun T hT => (h T hT).ge)

def times (L H : Rule) : Rule where
  toFun u := L fun A => H fun B => u (A ∪ B)
  map_add' u v := by
    change L (fun A => H ((fun B => u (A ∪ B)) + (fun B => v (A ∪ B)))) = _
    simp only [map_add]
    exact map_add L (fun A => H (fun B => u (A ∪ B))) (fun A => H (fun B => v (A ∪ B)))
  map_smul' a u := by
    change L (fun A => H (a • fun B => u (A ∪ B))) = _
    simp only [map_smul]
    exact map_smul L a (fun A => H (fun B => u (A ∪ B)))

lemma Localized.times (hl : Localized S L) (hh : Localized T H) :
    Localized (S ∪ T) (Surge.times L H) :=
  fun _ _ huv => hl _ _ (fun _ ha => hh _ _ fun _ hb => huv _ (Finset.union_subset_union ha hb))

lemma factor (hl : Localized S L) (hh : Localized T H)
    {u : Finset Point → ℝ} (hu : ∀ A ⊆ S, ∀ B ⊆ T, u (A ∪ B) = u A * u B) :
    times L H u = L u * H u := by
  change L (fun A => H fun B => u (A ∪ B)) = _
  rw [show L u * H u = L ((H u) • u) by rw [map_smul,smul_eq_mul,mul_comm]]
  refine hl.eq (fun A ha => ?_)
  change _ = H u * u A
  rw [mul_comm,show u A * H u = H ((u A) • u) by rw [map_smul,smul_eq_mul]]
  exact hh.eq (fun B hb => hu A ha B hb)

lemma Rate.mul (hf : Rate S p f c) (hg : Rate T p g d) (hp : 0 ≤ p)
    (h : Disjoint S T) : Rate (S ∪ T) p (fun X => f X * g X) (c*d) := by
  have h0 := hf.nonneg hp
  obtain ⟨hn,L,hl,he,hc⟩ := hf
  obtain ⟨hm,H,hh,hi,hd⟩ := hg
  refine ⟨fun X => mul_nonneg (hn X) (hm X),times L H,hl.times hh,?_,?_⟩
  · intro X
    rw [factor hl hh]
    · exact mul_le_mul (he X) (hi X) (hm X) ((hn X).trans (he X))
    · intro A _ B _
      unfold test mark
      rw [Finset.forall_mem_union]
      split_ifs <;> simp_all only [not_and,mul_zero,mul_one] <;> tauto
  · rw [factor hl hh]
    · exact mul_le_mul hc hd (hh.nonneg fun _ => pow_nonneg hp _) h0
    · intro A ha B hb
      rw [Finset.card_union_of_disjoint (Disjoint.mono ha hb h),pow_add]

lemma Rate.prod {α : Type*} {A : Finset α} {F : α → (Point → Prop) → ℝ}
    {u : α → ℝ} {B : α → Finset Point}
    (h : ∀ a ∈ A, Rate (B a) p (F a) (u a)) (hp : 0 ≤ p)
    (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b)) :
    Rate (A.biUnion B) p (fun X => ∏ a ∈ A, F a X) (∏ a ∈ A, u a) := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact Rate.one _ _
  | @insert a A ha ih =>
    simp only [Finset.prod_insert ha, Finset.biUnion_insert]
    apply (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun _ h' => h _ (Finset.mem_insert_of_mem h'))) hp
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨b,hb,hbz⟩ := Finset.mem_biUnion.mp hz'
    exact Finset.disjoint_left.mp (hd a b (by rintro rfl;contradiction)) hz hbz

end Bulk.Surge
