module

public import Bulk.ReefEnergy

/-! # Initial distinct labels along a permutation cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

def trail (π : Perm ι) (i : ι) (k : ℕ) := (range k).image fun r => (π^r) i

@[simp] lemma trail_empty (π : Perm ι) (i : ι) : trail π i 0 = ∅ := by simp [trail]

lemma trail_succ (π : Perm ι) (i : ι) (k : ℕ) :
    trail π i (k+1) = insert i (trail π (π i) k) := by
  ext l
  simp only [trail,mem_insert,mem_image,mem_range]
  constructor
  · rintro ⟨r,hr,rfl⟩
    cases r with
    | zero => simp
    | succ r => exact Or.inr ⟨r,by omega,by rw [pow_succ,Perm.mul_apply]⟩
  · rintro (rfl|⟨r,hr,rfl⟩)
    · exact ⟨0,by omega,by simp⟩
    exact ⟨r+1,by omega,by rw [pow_succ,Perm.mul_apply]⟩

lemma trail_mono (π : Perm ι) (i : ι) (h : j ≤ k) : trail π i j ⊆ trail π i k :=
  image_mono _ (range_mono h)

lemma trail_map (σ : Perm ι) (he : ∀ l, σ (π l) = τ (σ l)) (i : ι) (k : ℕ) :
    (trail π i k).image σ = trail τ (σ i) k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [trail_succ,trail_succ,image_insert,ih,he]

lemma trail_forward (π : Perm ι) (i : ι) (k : ℕ) :
    trail π i (k+1) = insert i ((trail π i k).image π) := by
  rw [trail_succ,trail_map π (π:=π) (τ:=π) (fun _ => rfl)]

lemma trail_fixed (π : Perm ι) (hi : π i = i) (k : ℕ) : trail π i (k+1) = {i} := by
  induction k with
  | zero => rw [trail_succ,trail_empty];rfl
  | succ k ih => rw [trail_succ,hi,ih];simp

def fullTrail (π : Perm ι) (k : ℕ) (i : ι) := (trail π i k).card = k
instance (π : Perm ι) (k : ℕ) (i : ι) : Decidable (fullTrail π k i) := by unfold fullTrail;infer_instance

lemma fullTrail_map (σ : Perm ι) (he : ∀ l, σ (π l) = τ (σ l)) (i : ι) (k : ℕ) :
    fullTrail τ k (σ i) ↔ fullTrail π k i := by
  rw [fullTrail,fullTrail,← trail_map σ he,card_image_of_injective _ σ.injective]

def fee (π : Perm ι) (k : ℕ) (i : ι) : ℝ≥0∞ := if fullTrail π k i then 1 else 2
lemma fee_map (σ : Perm ι) (he : ∀ l, σ (π l) = τ (σ l)) (i : ι) (k : ℕ) :
    fee τ k (σ i) = fee π k i := by simp only [fee,fullTrail_map σ he]

@[simp] lemma fee_zero (π : Perm ι) (i : ι) : fee π 0 i = 1 := by simp [fee,fullTrail]

lemma fee_le (π : Perm ι) (i : ι) (k : ℕ) : fee π k i ≤ 2 := by
  unfold fee;split <;> norm_num

end Bulk.Reef
