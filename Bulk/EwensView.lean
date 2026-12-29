module

public import Bulk.EwensLaw

/-! # A change of one draw sees at most the cycles represented by the sample -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

abbrev RelationTest (J : Type) := (J → J → Prop) → ℝ

def Bounded (F : RelationTest J) := ∀ R, 0 ≤ F R ∧ F R ≤ 1

def observe (F : RelationTest J) (π : Perm ι) (s : J → ι) :=
  F fun a b => π.SameCycle (s a) (s b)

def splice (o : J → Finset ι) (a : J) (C : Finset ι) (x y : J) :=
  update o a C x = update o a C y

def separate (o : J → Finset ι) (a x y : J) :=
  (x = a ∧ y = a) ∨ (x ≠ a ∧ y ≠ a ∧ o x = o y)

omit [Fintype ι] in
lemma outside {o : J → Finset ι} {C : Finset ι} (hc : C ∉ univ.image o) :
    splice o a C = separate o a := by
  have hn (x : J) : o x ≠ C := fun he => hc (mem_image.mpr ⟨x,mem_univ _,he⟩)
  funext x y
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    simp [splice,separate,hx,hy,hn,fun z => (hn z).symm]

omit [DecidableEq ι] in
lemma same (π : Perm ι) (i j : ι) : π.SameCycle i j ↔ orbit π i = orbit π j := by
  constructor
  · intro h
    ext k
    simp only [BoseGas2D.Gas.Tag.mem]
    exact ⟨h.symm.trans,h.trans⟩
  intro h
  rw [← BoseGas2D.Gas.Tag.mem,h,BoseGas2D.Gas.Tag.mem]

omit [DecidableEq ι] [Fintype J] in
lemma observe_update (F : RelationTest J) (π : Perm ι) (s : J → ι) (a : J) (i : ι) :
    observe F π (update s a i) = F (splice (orbit π ∘ s) a (orbit π i)) := by
  unfold observe
  apply congrArg F
  funext x y
  rw [same]
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp [splice,hx,hy]

def portion (π : Perm ι) (p : ι → ℝ) (C : Finset ι) := chance p fun i => orbit π i = C

lemma expand (hp : UnitLaw p) (F : RelationTest J) (π : Perm ι) (s : J → ι) (a : J) :
    avg p (fun i => observe F π (update s a i)) =
      let o := orbit π ∘ s
      F (separate o a) + ∑ C ∈ univ.image o,
        portion π p C * (F (splice o a C) - F (separate o a)) := by
  let o := orbit π ∘ s
  let b := F (separate o a)
  let g (C : Finset ι) := F (splice o a C)-b
  have he (i : ι) : observe F π (update s a i) =
      b + ∑ C ∈ univ.image o, mark (orbit π i = C) * g C := by
    rw [observe_update]
    by_cases hi : orbit π i ∈ univ.image o
    · rw [sum_eq_single_of_mem (orbit π i) hi
        (fun C _ hC => by rw [mark_false (Ne.symm hC),zero_mul]),mark_true rfl,one_mul]
      unfold g b o; ring
    rw [sum_eq_zero (fun C hC => by
      rw [mark_false (show orbit π i ≠ C from fun e => hi (e.symm ▸ hC)),zero_mul]),add_zero]
    exact congrArg F (outside hi)
  simp_rw [he]
  rw [avg_add,hp.const,avg_sum p _ (fun C i => mark (orbit π i = C) * g C)]
  simp only [avg_right]
  rfl

lemma replace_bound {F : RelationTest J} (hF : Bounded F) (hp : UnitLaw p) (hq : UnitLaw q)
    (hθ : 0 ≤ θ) (hb : ∀ C, |portion π p C - portion π q C| ≤ θ)
    (s : J → ι) (a : J) :
    avg p (fun i => observe F π (update s a i)) ≤
      avg q (fun i => observe F π (update s a i)) + Fintype.card J * θ := by
  rw [expand hp,expand hq]
  dsimp only
  rw [add_assoc,add_le_add_iff_left,← sub_le_iff_le_add', ← sum_sub_distrib]
  let o := orbit π ∘ s
  refine (sum_le_sum (g:=fun _ => θ) fun C _ => ?_).trans ?_
  · rw [← sub_mul]
    have h1 : |F (splice o a C) - F (separate o a)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hF (splice o a C),hF (separate o a)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (hb C) h1 (abs_nonneg _) hθ).trans_eq (mul_one _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans_eq card_univ)) hθ

end Bulk.Ewens
