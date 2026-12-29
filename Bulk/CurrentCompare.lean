module

public import Bulk.CurrentTilt
public import Bulk.ReefTrace

/-! # Comparison between two tilts at the particle number maximizing the later trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

lemma total_finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hw : ∀ y, W y ≤ U) (hu : U ≠ ∞) (j : ℕ) : total v L (1/T) W j ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n:=j) hu)
    (show Surf.Z v L T j ≠ ∞ from ENNReal.ofReal_ne_top))
  rw [← stop_branch hv hL hT j]
  refine mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left ?_ _) _
  calc
    factors W P ≤ ∏ _ : Fin j, U := Finset.prod_le_prod' (fun i _ => hw _)
    _ = U^j := by simp

lemma total_step (h : Plan hv hL ht s ε k u H U B M)
    (hx : 0 ≤ x) (hf : Measurable f) (h₀ : ∀ p, 0 ≤ f p)
    (hd : ∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, disk L s z p ∂ν)
    (hb : 0 ≤ b) (hab : b ≤ a) (hu : ∀ p, tilt x a f p ≤ U)
    (n : ℕ) (hK : ∀ j ≤ n, total v L t (tilt x a f) j ≤ K) :
    total v L t (tilt x a f) n ≤ total v L t (tilt x b f) n +
      ENNReal.ofReal (a-b)*(ν Set.univ*(M*K)) := by
  cases n with
  | zero =>
    have he : total v L t (tilt x a f) 0 = total v L t (tilt x b f) 0 := by
      simp [Lagoon.total,factors]
    rw [he];exact le_self_add
  | succ n =>
    have hw (p : Space) : 1 ≤ tilt x a f p := by
      rw [tilt,ENNReal.one_le_ofReal]
      exact Real.one_le_exp_iff.mpr
        (add_nonneg hx (mul_nonneg (hb.trans hab) (h₀ p)))
    have hm := tilt_meas x a hf
    have hmix := mixture hd hv hL ht hm n (h.local_bound hm hw hu n hK)
    refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_right hmix _))
    have hp : Measurable fun P : Vec Space (n+1) =>
        probe (fun p => ENNReal.ofReal (f p)) P * weight v L t (tilt x a f) P :=
      Measurable.mul (Finset.measurable_sum _ fun i _ =>
        hf.ennreal_ofReal.comp (measurable_pi_apply i)) (weight_meas hv hL ht hm _)
    rw [← mean_const L _ hp,← mean_weight v L t (tilt x b f),← mean_add L (weight_meas hv hL ht (tilt_meas x b hf) _)]
    exact mul_le_mul_right (lintegral_mono (tilt_bound v L t x h₀ hab)) _

end Bulk.Current
