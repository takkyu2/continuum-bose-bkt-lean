module

public import Bulk.PondScreen

/-! # Spreading the surviving witness over the last free step -/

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
variable {W D : Weight}
variable {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}

lemma late_point (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n : ℕ) (y : Space) :
    (∫⁻ q in cell L, f q * hop L a q y * openEnd v L t (watch W (witness q) n) y y) ≤
      H * (g y * openEnd v L t (W n) y y) := by
  let R := fun P : Vec Space n => W n P * symHeat v L t (put y P) (put y P)
  have hm : Measurable R :=
    (hw.meas n).mul (phys_meas hv hL ht (X:=fun P => put y P) (Y:=fun P => put y P)
      (by fun_prop) (by fun_prop))
  have hh : Measurable (fun z : Space × Vec Space n =>
      f z.1 * hop L a z.1 y * witness z.1 n z.2 * R z.2) :=
    (((h.inner.comp measurable_fst).mul (by fun_prop)).mul (h.joint n)).mul (hm.comp measurable_snd)
  have he (q : Space) : f q * hop L a q y * openEnd v L t (watch W (witness q) n) y y =
      mean L (fun P => f q * hop L a q y * witness q n P * R P) := by
    have he' : Measurable (fun P => watch W (witness q) n P * symHeat v L t (put y P) (put y P)) :=
      Measurable.mul ((hw.meas n).mul ((h.hit q).meas n))
        (phys_meas hv hL ht (X:=fun P => put y P) (Y:=fun P => put y P)
          (by fun_prop) (by fun_prop))
    rw [openEnd,← mean_const L _ he']
    refine congrArg (mean L) (funext fun P => ?_)
    unfold R watch;ring
  simp_rw [he]
  change _ ≤ H * (g y * mean L R)
  rw [← mul_assoc,← mean_const L _ hm]
  unfold mean
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)),
    lintegral_lintegral_swap hh.aemeasurable]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  have ha : Measurable (fun q => f q * hop L a q y * witness q n P) :=
    Measurable.mul (Measurable.mul h.inner (by fun_prop))
      ((h.joint n).comp (measurable_id.prodMk measurable_const))
  rw [lintegral_mul_const _ ha]
  exact mul_le_mul_left (h.late P y) _

lemma late_total (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n : ℕ)
    (hK : (∫⁻ p in cell L, g p * openEnd v L t (W n) p p) ≤ K) :
    (∫⁻ q in cell L, ∫⁻ y in cell L, f q * hop L a q y * openEnd v L t (watch W (witness q) n) y y)
       ≤ H * K := by
  have hm := diagonal_meas hv hL ht (hw.meas n)
  have ha : Measurable (fun z : Space × Space =>
      f z.1 * hop L a z.1 z.2 * openEnd v L t (watch W (witness z.1) n) z.2 z.2) := by
    refine Measurable.mul (Measurable.mul (h.inner.comp measurable_fst) (by fun_prop)) ?_
    refine open_meas hv hL ht (Z:=fun z : Space × Space => watch W (witness z.1) n)
      ?_ measurable_snd measurable_snd
    exact ((hw.meas n).comp measurable_snd).mul
      ((h.joint n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine le_trans ?_ (mul_le_mul_right hK H)
  have he : Measurable (fun p => g p * openEnd v L t (W n) p p) := h.outer.mul hm
  rw [lintegral_lintegral_swap ha.aemeasurable,← lintegral_const_mul _ he]
  exact lintegral_mono (late_point hv hL ht h hw n)

end Bulk.Pond
