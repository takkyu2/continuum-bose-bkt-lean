module

public import Bulk.TagUpper
public import Bulk.TagMax
import Gas.TagNormal

/-! # Exponential cycle tails above the ideal curve -/
@[expose] public section
noncomputable section
open scoped ENNReal
open BoseGas2D.Gas (orbit)
namespace Bulk

variable {v : Space → ℝ≥0∞}

theorem pair_identity (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    pairProbability v L T n = tagMean v L T n (fun k => ((k-1:ℕ) : ℝ)) / n := by
  unfold pairProbability
  simp_rw [div_eq_inv_mul]
  rw [Tag.scale,Tag.all_labels hv hL hT (fun k => Nat.cast_nonneg (k-1))]
  rw [mul_inv, mul_left_comm, ← mul_assoc _ _ (tagMean _ _ _ _ _),
    ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]

theorem pair_bound (hv : IsRepulsive v) {L T C c : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (hc : 0 < c) (h : tagMean v L T n (fun k => Real.exp (c*k)) ≤ C) :
    pairProbability v L T n ≤ C / c / n := by
  rw [pair_identity hv hL hT]
  refine div_le_div_of_nonneg_right ((le_div_iff₀' hc).mpr (le_trans ?_ h)) (Nat.cast_nonneg _)
  unfold tagMean
  rw [← Tag.scale]
  refine Tag.mono hv hL hT fun π => ?_
  have h' (k : ℕ) : c * ((k-1:ℕ):ℝ) ≤ Real.exp (c*k) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le k 1)) hc.le).trans
      (by linarith [Real.add_one_le_exp (c*k)])
  exact h' _

namespace Tag
open BoseGas2D.Gas.Tag (exp_series)
/-- The subcritical canonical ratio estimate controls the *actual* cycle of a tagged particle. -/
theorem moment {ρ T R D c : ℝ} (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hD : 0 < D) (hc : 0 < c)
    (hr : ∀ L : ℝ, max 1 (Real.sqrt (1/T)) ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 3 → ∀ i ≤ N,
      torusPart v L T m j (N-i) ≤ ENNReal.ofReal (D * Real.exp (-c * i)) *
        torusPart v L T m j N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (L : ℝ), max 1 (Real.sqrt (1/T)) ≤ L →
      ρ/2 * L^3 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ R * ρ * L^3 →
      tagMean v L T n (fun k => Real.exp (c/2 * k)) ≤ C := by
  let A := D * (1 - Real.exp (-c/2))⁻¹
  have he : 0 < 1 - Real.exp (-c/2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hA : 0 < A := by unfold A; positivity
  have hp := prefactor_pos hT
  let C := 2 * (prefactor T) * A / ρ
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n L hL hn hN => by_series hv hL hT
    (a := fun k => D * Real.exp (-c * k)) (fun _ => by positivity)
    (fun _ => by positivity) (fun m j _ _ hi => hr L hL m j _ hN _ hi) hC.le ?_⟩
  have hL0 := one_pos.trans_le ((max_le_iff.mp hL).1)
  refine (mul_le_mul_of_nonneg_left (exp_series hc hD n) (by positivity :
    0 ≤ L^3 * (prefactor T))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hC.le)
  unfold C A
  exact le_of_eq (by field_simp)

end Tag

/-- Probability of a macroscopic cycle is exponentially small at fixed ρ,T
in the dilute normal region. -/
theorem cycles_normal (hv : IsRepulsive v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < δ → (1+ε)*idealTemperature ρ ≤ T →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (L : ℝ), max 1 (Real.sqrt (1/T)) ≤ L →
        ρ/2 * L^3 ≤ ((n+1 : ℕ) : ℝ) → ((n+1 : ℕ) : ℝ) ≤ (1+ε) * ρ * L^3 →
        tagMean v L T n (fun k => Real.exp (c*k)) ≤ C ∧
        pairProbability v L T n ≤ C / c / n ∧
        ∀ d : ℕ, (d : ℝ) * Real.exp (c * d) * boseMean v L T (n+1)
          (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1 : ℕ) : ℝ) * C := by
  have hR : 0 < 1+ε := by positivity
  have hr : 0 < critical / Real.sqrt (1+ε) := div_pos critical_pos (by positivity)
  have hs : 1 < Real.sqrt (1+ε) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hc := div_lt_self critical_pos hs
  obtain ⟨δ,hδ,h⟩ := dilute_ratio hv hr hc hR
  refine ⟨δ,hδ,fun ρ T hρ hd hT => ?_⟩
  have ht := (mul_pos hR (ideal_pos hρ)).trans_le hT
  obtain ⟨D,c,hD,hc',h'⟩ := h ρ T hρ hd ht (below_capacity hε hρ hT)
  obtain ⟨C,hC,hb⟩ := Tag.moment hv hρ ht hD hc' h'
  refine ⟨C,c/2,hC,by positivity,fun n L hL hn hN => ?_⟩
  have hl := one_pos.trans_le (max_le_iff.mp hL).1
  have hi := hb n L hL hn hN
  refine ⟨hi,pair_bound hv hl ht n (by positivity) hi,fun d => ?_⟩
  exact (Tag.event hv hl ht n d (by positivity : 0 ≤ c/2)).trans
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

end Bulk
