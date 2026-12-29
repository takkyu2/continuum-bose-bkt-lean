module

public import Bulk.HalfClass

/-! # Replacing one coordinate under a finite product law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

def prodLaw (w : J → ι → ℝ) (s : J → ι) := ∏ a, w a (s a)

lemma prod_unit (hw : ∀ a, UnitLaw (w a)) : UnitLaw (prodLaw w) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (hw i).nn _,?_⟩
  unfold prodLaw
  rw [← Fintype.prod_sum w]
  simp [fun a => (hw a).prob]

def fresh (a : J) (x : (J → ι) × ι) := (update x.1 a x.2, x.1 a)

omit [Fintype J] [Fintype ι] in
lemma fresh_twice (a : J) : Involutive (fresh a (ι:=ι)) := by
  intro x
  simp [fresh]

omit [Fintype ι] in
lemma fresh_prod (a : J) (hw : ∀ b, b ≠ a → w b = w' b) (s : J → ι) (i : ι) :
    prodLaw w s * w' a i = prodLaw w' (update s a i) * w a (s a) := by
  have h1 : (∏ b ∈ univ.erase a, w b (s b)) = ∏ b ∈ univ.erase a, w' b (update s a i b) := by
    refine prod_congr rfl fun b hb => ?_
    have hba := (mem_erase.mp hb).1
    rw [update_of_ne hba,hw b hba]
  unfold prodLaw
  rw [← mul_prod_erase _ (fun b => w b (s b)) (mem_univ a),
      ← mul_prod_erase _ (fun b => w' b (update s a i b)) (mem_univ a),
      update_self,h1]
  ring

lemma resample (a : J) (hw : UnitLaw (w a)) (h : ∀ b, b ≠ a → w b = w' b)
    (F : (J → ι) → ℝ) :
    avg (prodLaw w) (fun s => avg (w' a) fun i => F (update s a i)) =
    avg (prodLaw w') F := by
  let G (x : (J → ι) × ι) := prodLaw w' x.1 * (w a x.2 * F x.1)
  have hr : (∑ x, G x) = avg (prodLaw w') F := by
    rw [Fintype.sum_prod_type]
    simp [avg,G,← mul_sum,← sum_mul,hw.prob]
  rw [← hr, ← Fintype.sum_bijective (fresh a) (fresh_twice a).bijective _ G
    (fun x => show prodLaw w x.1 * (w' a x.2 * F (update x.1 a x.2)) = G (fresh a x) by
      simp only [G,fresh,← mul_assoc,fresh_prod a h])]
  simp only [Fintype.sum_prod_type,avg,mul_sum]

def iid (J : Type) [Fintype J] (p : ι → ℝ) := prodLaw fun _ : J => p

lemma iid_unit (J : Type) [Fintype J] [DecidableEq J] (hp : UnitLaw p) : UnitLaw (iid J p) :=
  prod_unit fun _ => hp

lemma fresh_one (hp : UnitLaw p) (a : J) (F : (J → ι) → ℝ) :
    avg (iid J p) (fun s => avg p fun i => F (update s a i)) = avg (iid J p) F :=
  resample (w:=fun _ => p) (w':=fun _ => p) a hp (fun _ _ => rfl) F

lemma interchange {α β : Type} [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ)
    (F : α → β → ℝ) :
    avg u (fun x => avg v (F x)) = avg v (fun y => avg u (fun x => F x y)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Bulk.Ewens
