module

public import Bulk.HalfWideTrace
public import Bulk.FugacityActivity

/-! # Relative control of canonical ratios down to zero thermal density -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace Bulk.Warm

open Fugacity AddOne LoopBounds
variable {v w : Space → ℝ≥0∞} {L : ℝ} {n : ℕ}

lemma zero_legal : IsRepulsive (0 : Space → ℝ≥0∞) :=
  ⟨measurable_const,fun _ => rfl,⟨1,one_pos,fun _ => bot_le⟩,⟨1,one_pos,fun _ _ => rfl⟩⟩

@[simp] lemma zero_strength : strength (0 : Space → ℝ≥0∞) = 0 := by simp [strength]

lemma empty (v w : Space → ℝ≥0∞) (L : ℝ) : partZ v L 0 = partZ w L 0 := by
  have he (m : ℕ) : energy (ι:=Fin 0) v L m = energy w L m := by
    funext X
    simp [energy]
  simp only [partZ,partitionFunction,gibbsKernel,planeKernel,he]

open Half in
lemma free_bound (hv : IsRepulsive v) (hL : 0 < L) (n : ℕ) :
    ((n+1:ℕ):ℝ) * partZ v L (n+1) ≤ ((n:ℝ) + L^3 * torus L 1) * partZ v L n := by
  let ht := one_div_pos.mpr (one_pos : (0:ℝ)<1)
  have h : tr (Half.heat hv hL ht (n+1)) ≤ tr (wide hv hL ht 1 n) := by
    unfold tr
    refine mul_le_mul_right (sum_le_sum fun π _ => lintegral_mono fun X => ?_) _
    rw [wide_val,one_mul]
    exact heat_drop hv hL ht X (X ∘ π)
  have hh := (mul_le_mul_right h ((n+1:ℕ):ℝ≥0∞)).trans
    (wide_tr hv hL ht one_pos n)
  rw [heat_tr hv hL one_pos,heat_tr hv hL one_pos,one_mul,div_one] at hh
  have hz := partZ_pos hv hL n
  have hn := partZ_pos hv hL (n+1)
  have hc := torus_nn L 1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),torus,Nat.cast_one,
    ENNReal.ofReal_toReal (pheat_ne_top hL one_pos _)]
  exact hh

lemma lower (hp : IsRepulsive v) (hL : 0 < L) (n : ℕ) :
    ((n+1:ℕ):ℝ)/L^3 ≤ (((n+1:ℕ):ℝ)/L^3 + torus L 1) * step (partZ v L) n := by
  have hz := partZ_pos hp hL n
  have hz' := partZ_pos hp hL (n+1)
  have h := free_bound hp hL n
  unfold step
  field_simp
  push_cast at *
  nlinarith

lemma upper (hv : IsRepulsive v) (hL : 1 ≤ L)
    (hn : ((n+1:ℕ):ℝ) / L^3 ≤ 1) :
    corrected 1 (strength v) 1 * step (partZ v L) n ≤ ((n+1:ℕ):ℝ)/L^3 := by
  have hl := one_pos.trans_le hL
  have h := obstruction hv hL one_pos ((div_le_iff₀ (by positivity : 0 < L^3)).mp hn)
    (Nat.succ_le_succ (Nat.zero_le n))
  simpa [step] using h

variable {x ε : ℝ}

lemma small (he : 0 < ε) :
    ∀ᶠ p in near 0, p.density + torus p.L 1 ≤ Real.exp ε * corrected 1 (strength p.v) 1 := by
  have ht := (torus_lim le_rfl).comp (period_lim (x:=0))
  have hc : Continuous (fun a : ℝ => Real.exp ε * corrected 1 a 1) := by
    unfold corrected
    fun_prop (disch := exact (vacuum_pos le_rfl).ne')
  have hh : 0 + vacuum 1 < Real.exp ε * corrected 1 0 1 := by
    simpa [corrected] using
      (lt_mul_of_one_lt_left (vacuum_pos (k:=1) le_rfl) (Real.one_lt_exp_iff.mpr he))
  obtain ⟨a,h₁,h₂⟩ := exists_between hh
  have h₃ := (hc.continuousAt.tendsto.comp (weak (x:=0))).eventually_const_le h₂
  filter_upwards [(dense.add ht).eventually_le_const h₁,h₃] with p hp hq
  exact hp.trans hq

lemma gap_zero (he : 0 < ε) :
    ∀ᶠ p in near 0, ∀ w : Space → ℝ≥0∞, IsRepulsive w →
      p.ratio ≤ Real.exp ε * step (partZ w p.L) p.n := by
  filter_upwards [legal,dense.eventually_le_const one_pos,small he] with p hp hd hu
  intro w hw
  have hL := one_pos.trans_le hp.2
  have hz : 0 ≤ step (partZ w p.L) p.n := div_nonneg (partZ_pos hw hL _).le (partZ_pos hw hL _).le
  apply le_of_mul_le_mul_left _ (corrected_pos (D:=1) (I:=strength p.v) (k:=1) le_rfl)
  refine (upper hp.1 hp.2 hd).trans ((lower hw hL p.n).trans ?_)
  exact (mul_le_mul_of_nonneg_right hu hz).trans_eq (by ring)

end Bulk.Warm
