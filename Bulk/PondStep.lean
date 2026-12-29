module

public import Bulk.PondSplit

/-! # A witness can be removed or persist among the remaining particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pond
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
open Current
variable {G J : Law n} {α β γ R E : ℝ≥0∞} {A x r₀ : ℝ} {X Y : Space}

abbrev Weight := (n : ℕ) → Law n

structure Regular (W : Weight) (U : ℝ≥0∞) : Prop where
  meas : ∀ n, Measurable (W n)
  sym : ∀ n, Symm (W n)
  lo : ∀ {n} (P : Vec Space n) (p : Space), W n P ≤ W (n+1) (put p P)
  hi : ∀ {n} (P : Vec Space n) (p : Space), W (n+1) (put p P) ≤ U * W n P

lemma advance (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) {G : Law (n+1)}
    (hG : Measurable G) (hs : Symm G) (p q : Space) :
    openEnd v L t G p q ≤ hop L t p q * mass v L t G +
      ∫⁻ y in cell L, hop L t p y * openEnd v L t (fun X : Vec Space n => G (put y X)) y q := by
  have hm : Measurable (fun P => G P * symHeat v L t P P) :=
    hG.mul (phys_meas hv hL ht measurable_id measurable_id)
  rw [← exits hv hL ht hG hs,mass,← mean_const L _ hm,← mean_add L (hm.const_mul _)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  refine le_trans (mul_le_mul_right (split_row hv hL ht P p q) (G P)) ?_
  rw [mul_add,mul_left_comm _ (hop _ _ _ _)]

structure Visit (D : Weight) (F : Space → ℝ≥0∞) : Prop where
  meas : ∀ n, Measurable (D n)
  sym : ∀ n, Symm (D n)
  bound : ∀ {n} (P : Vec Space n), D n P ≤ 1
  step : ∀ {n} (P : Vec Space n) (p : Space), D (n+1) (put p P) ≤ D n P + F p

def watch (W D : Weight) (n : ℕ) : Law n := fun P => W n P * D n P

lemma visit_step {W D : Weight} (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hd : Visit D F) (n : ℕ) (p q : Space) :
    openEnd v L t (watch W D (n+1)) p q ≤ hop L t p q * mass v L t (W (n+1)) +
      ∫⁻ y in cell L, hop L t p y * (U * (openEnd v L t (watch W D n) y q +
        F y * openEnd v L t (W n) y q)) := by
  have hm : ∀ n, Measurable (watch W D n) := fun n => (hw.meas n).mul (hd.meas n)
  have hs : Symm (watch W D (n+1)) := by
    intro P σ
    rw [watch,watch,hw.sym _ P σ,hd.sym _ P σ]
  refine (advance hv hL ht (hm _) hs _ _).trans (add_le_add (mul_le_mul_right ?_ _) ?_)
  · exact mul_le_mul_right (lintegral_mono fun P =>
      mul_le_mul_left ((mul_le_mul_right (hd.bound P) (W (n+1) P)).trans_eq (mul_one _)) _) _
  refine lintegral_mono fun y => mul_le_mul_right ?_ _
  rw [← open_scalar hv hL ht (hw.meas n),← open_add hv hL ht (hm n),
    ← open_scalar hv hL ht (G:=fun P => watch W D n P + F y * W n P) ((hm n).add ((hw.meas n).const_mul _))]
  refine open_mono _ _ _ _ _ fun P => ?_
  exact (mul_le_mul' (hw.hi P y) (hd.step P y)).trans_eq (by unfold watch;ring)

end Bulk.Pond
