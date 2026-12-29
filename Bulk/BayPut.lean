module

public import Bulk.BayLeg

/-! # Fubini at the distinguished row of the ordered heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open Cut
variable {J : ℕ}

lemma outer {S : Type} [MeasureSpace S] [SigmaFinite (volume : Measure S)]
    {f : Vec S (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Z, f Z) = ∫⁻ F : Vec S n, ∫⁻ p, f (put p F) := by
  rw [volume_pi,Unfold.lintegral_pi_cons _ hf,← volume_pi]
  exact lintegral_lintegral_swap (show Measurable fun z : S × Vec S n => f (put z.1 z.2)
    from hf.comp (put_meas measurable_fst measurable_snd)).aemeasurable

lemma cons_put (p : Space) (P : Vec Space n) (F : Fin j → Space) (Z : Vec (Fin j → Space) n) :
    consPath (put p P) (put F Z) = put (put p F) (consPath P Z) := by
  funext i; cases i using Fin.cases <;> simp [consPath,put]

lemma zero_row (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hk : 0 < k) (hs : L / k ≤ √(duration h j))
    (p q : Space) (P Q : Vec Space n) :
    pathInt (energy v L (cutoff hv hL)) h j (put p P) (put q Q)
      (tagged L k I (credit v A R (duration h j) h) 0) ≤
    risk v A R (duration h j) h I.card *
      (walk (duration h j) p q * steps v L h (cutoff hv hL) j P Q) := by
  let m := cutoff hv hL
  let c := credit v A R (duration h j) h
  have hm : Measurable fun Z : Vec (Fin j → Space) (n+1) =>
      pathWeight (energy v L m) h (consPath (put p P) Z) (put q Q) *
        tagged L k I c 0 (consPath (put p P) Z) :=
    ((measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
      (measurable_consPath_right _)).mul ((tagged_meas _ _ _ _ _).comp (measurable_consPath_right _))
  have hu : Measurable fun Z : Vec (Fin j → Space) n =>
      pathWeight (energy v L m) h (consPath P Z) Q :=
    (measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp (measurable_consPath_right _)
  have he : steps v L h m j P Q = ∫⁻ Z : Vec (Fin j → Space) n,
      pathWeight (energy v L m) h (consPath P Z) Q :=
    Unfold.ofReal_gridKernel (measurable_energy hv.measurable _ _) (energy_nonneg _ _ _) hh _ _ _
  rw [pathInt,outer hm,he,← mul_assoc,← lintegral_const_mul _ hu]
  refine lintegral_mono fun Z => ?_
  simp_rw [cons_put]
  rw [leg_integral hv,mul_comm (pathWeight _ _ _ _)]
  exact mul_le_mul_left (inner_gain hv hc hr hL hh hh' ht hi hk hs p q _) _

end Bulk.Bay
