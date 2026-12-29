module

public import Bulk.LapLimit
public import Bulk.LapPaid
public import Bulk.DriftLaw

/-! # Uniform control of every cycle in a canonical sample -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding

def running (L q : ℝ) (b : Fin 3 → ℤ) {n : ℕ} : Event n :=
  fun π u => ∃ i : Fin n, q*(orbit π i).card <
    ‖period L ((∑ j ∈ orbit π i, u j) - (orbit π i).card • b)‖

theorem fast (hv : IsRepulsive v) (hρ : 0 < ρ) (hD : 0 < D) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^3) :
    Winding.prob v L T (running (n:=n+1) L (cutoff v ρ D T) 0) ≤
      L^3 * (factor T * Real.exp (-(D*L))) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hf := factor_pos hT
  have he : running (n:=n+1) L (cutoff v ρ D T) 0 = occurs (breach L (cutoff v ρ D T)) := by
    ext π u; simp only [running,occurs,breach,smul_zero,sub_zero]
  rw [he]
  exact Lap.prob_le hv hl hT _ (by positivity) (all_lengths hv hρ hD hT hL hn)

lemma up_running (L q : ℝ) (b : Fin 3 → ℤ) :
    up b (running (n:=n) L q b) = running L q 0 := by
  ext π u
  simp [Winding.up,running,Finset.sum_add_distrib]

lemma prob_mono (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F G : Event n} (h : ∀ π u, F π u → G π u) :
    Winding.prob v L T F ≤ Winding.prob v L T G := by
  have h₀ : Winding.prob v L T (n:=n) (fun _ _ => False) = 0 := by
    simp [Winding.prob,boseMean]
  simpa only [h₀,add_zero] using prob_subadditive hv hL hT (F:=F) (G:=G)
    (H:=fun _ _ => False) (fun π u hf => .inl (h π u hf))

lemma sliced (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (w : Fin 3 → ℤ) (F : Event n) :
    Winding.prob v L T (slice w F) ≤ Winding.prob v L T F :=
  prob_mono hv hL hT (fun _ _ h => h.2)

theorem drift_error (hv : IsRepulsive v) (hρ : 0 < ρ) (hD : 0 < D) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^3)
    {M : ℝ} {w : Fin 3 → ℤ}
    (h : L^3 * (factor T * Real.exp (-(D*L))) ≤ M * windProb v L T (n+1) w)
    (b : Fin 3 → ℤ) :
    Winding.prob v L T (slice (n:=n+1) (w+(n+1) • b) (running L (cutoff v ρ D T) b)) ≤
      M * windProb v L T (n+1) (w+(n+1) • b) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  rw [boost_event hv hl hT (Nat.succ_pos _),boost_prob hv hl hT (Nat.succ_pos _),up_running,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left
    ((sliced hv hl hT _ _).trans ((fast hv hρ hD hT hL hn).trans h))
    (Real.exp_pos _).le

end Bulk.Lap
