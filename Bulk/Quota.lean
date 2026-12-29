module

public import Bulk.RotorAtoms

/-! # Tests with a lower bound growing linearly with the number of blocks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {z : Space} {u v j t s : ℕ} {f : ℝ → ℝ} {G : Type} {ω : G → ℝ}
    {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}

lemma flip_affine (a c d : ℝ) (f : ℝ → ℝ) :
    flipAvg a (fun x => c + d*f x) = fun x => c + d*flipAvg a f x := by
  ext x;unfold flipAvg;ring

lemma fan_affine (z : Space) (n : ℕ) (c d : ℝ) (f : ℝ → ℝ) :
    fan z n (fun x => c + d*f x) = fun x => c + d*fan z n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_comm n 1,fan_add,fan_add,ih]
    simp only [show fan z 1 = step z from rfl,step,Function.comp_apply,flip_affine]

lemma fan_sub (z : Space) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    fan z n (fun x => f x-c) = fun x => fan z n f x-c := by
  simpa only [sub_eq_add_neg,one_mul,add_comm (-c)] using fan_affine z n (-c) 1 f

structure Quota (z : Space) (u t : ℕ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  cap : ∃ H : ℝ, 0 ≤ H ∧ ∀ x, f x ≤ H
  line : ∀ i : ℕ, i ≤ t → ∀ x, (i:ℝ) ≤ fan z (i*u) f x

lemma Quota.drop (hf : Quota z u (s+t) f) (hj : j ≤ t) (x : ℝ) :
    Quota z u s (fun y => fan z (j*u) f (y+x) - j) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  have hb : Bounded H (X:=ℝ) (fun _ => f) :=
    ⟨hf.meas.comp measurable_snd,fun _ => hf.nn,fun _ => h⟩
  have hc := hb.fan z (j*u)
  refine ⟨(hc.along (measurable_id.add_const _)).sub_const _,
    fun y => sub_nonneg.mpr (hf.line j (by omega) _),
    ⟨H,hH,fun y => (sub_le_self _ (Nat.cast_nonneg _)).trans (hc.le 0 _)⟩,?_⟩
  intro i hi y
  rw [fan_sub,fan_translate,← fan_add,← add_mul,le_sub_iff_add_le,← Nat.cast_add]
  exact hf.line (i+j) (by omega) _

def Pays (z : Space) (u t : ℕ) (ω : G → ℝ) (a : G → ℝ≥0∞) (U : ℝ≥0∞) : Prop :=
  ∀ f, Quota z u t f → U ≤ ∑' g, a g * ENNReal.ofReal (f (ω g))

lemma Credits.start (ha : Credits z u ω a U) : Pays z u 1 ω a U := by
  intro f hf
  refine ha _ ⟨hf.meas,hf.nn,hf.cap,?_⟩
  simpa using hf.line 1 le_rfl

lemma Pays.le (ha : Pays z u t ω a U) : U ≤ (t:ℝ≥0∞)*(∑' g, a g) := by
  have hq : Quota z u t (fun _ => t) :=
    ⟨measurable_const,fun _ => Nat.cast_nonneg _,⟨t,Nat.cast_nonneg _,fun _ => le_rfl⟩,
     fun i hi => fan_floor (fun _ => by exact_mod_cast hi) _ _⟩
  simpa only [ENNReal.ofReal_natCast,ENNReal.tsum_mul_right,mul_comm] using ha _ hq

end Bulk.Roll
