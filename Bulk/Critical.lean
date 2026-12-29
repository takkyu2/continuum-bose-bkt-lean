module

public import Bulk.FreeInsert
public import Gas.Renewal

/-! # The ideal-gas coefficient from the finite renewal sum -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Disk
namespace Bulk

lemma vac_summable : Summable (fun k : ℕ => vacuum (k+1)) := by
  have h : Summable (fun k : ℕ => vacuum k) := by
    have hs := (Real.summable_nat_rpow (p := -(3/2:ℝ))).2 (by norm_num)
    convert hs.mul_left ((4 * Real.pi)^(-(3/2:ℝ))) using 1
    funext k
    exact Real.mul_rpow (by positivity) (by positivity)
  exact (summable_nat_add_iff 1).2 h

lemma critical_pos : 0 < critical :=
  vac_summable.tsum_pos (fun k => (vacuum_pos (by omega)).le) 0 (vacuum_pos (by omega))

lemma critical_zeta : critical =
    (4*Real.pi)^(-(3/2:ℝ)) * (∑' k : ℕ, (k+1:ℝ)^(-(3/2:ℝ))) := by
  rw [critical, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold vacuum
  push_cast
  exact Real.mul_rpow (by positivity) (by positivity)

lemma finite_vacuum {r : ℝ} (h : r < critical) :
    ∃ B : ℕ, r < ∑ k ∈ Finset.Icc 1 B, vacuum k := by
  obtain ⟨B,hB⟩ := (vac_summable.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds h)).exists
  refine ⟨B,?_⟩
  rw [show Finset.Icc 1 B = Finset.Ico 1 (B+1) by ext; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [Nat.add_comm 1] using hB

lemma block_tilt (v : Space → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (h : r < critical) :
    ∃ B : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ →
      1 ≤ ∑ k ∈ Finset.Icc 1 B, freeWeight v r T k * Real.exp (-T * k) := by
  obtain ⟨B,hB⟩ := finite_vacuum h
  let f := fun T : ℝ => ∑ k ∈ Finset.Icc 1 B, freeWeight v r T k * Real.exp (-T * k)
  have hf : Continuous f := by unfold f freeWeight; fun_prop
  have hf0 : 1 < f 0 := by
    simpa [f,freeWeight,← Finset.sum_div] using (one_lt_div hr).2 hB
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually (lt_mem_nhds hf0))
  exact ⟨B,δ,hδ,fun T hT ht => (hd (show dist T 0 < δ by rwa [Real.dist_0_eq_abs,abs_of_pos hT])).le⟩

variable {v : Space → ℝ≥0∞}

theorem block_ratio (hv : IsRepulsive v) {r : ℝ} (hr : 0 < r) (h : r < critical) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ L : ℝ, 0 < L → 1/T ≤ L^2 → ∀ m j N : ℕ, (N : ℝ) ≤ r * thermal T * L^3 →
        ∀ k ≤ N, torusPart v L T m j (N-k) ≤
          ENNReal.ofReal (C * Real.exp (-T * k)) * torusPart v L T m j N := by
  obtain ⟨B,δ,hδ,hd⟩ := block_tilt v hr h
  refine ⟨δ,hδ,fun T hT ht => ?_⟩
  let q := insertionCost v (thermal T) T r
  have hτ := thermal_pos hT
  have hq : 0 < q := cost_pos hτ hT hr
  refine ⟨headCost q T B,headCost_pos _ _ _, fun L hL hb m j N hN k hk => ?_⟩
  refine renewal_ratio (P := torusPart v L T m j) hq ?_ (hd T hT ht)
    (fun n hn hn' => return_rec hv hr hL hT hb m j n B hn' ((Nat.cast_le.mpr hn).trans hN))
    (fun n hn i hi => ratio_many hv hτ hL hT hr m j n ((Nat.cast_le.mpr hn).trans hN) i hi)
    k N le_rfl hk
  intro i hi
  exact mul_nonneg (div_nonneg (vacuum_pos (Finset.mem_Icc.mp hi).1).le hr.le) (Real.exp_pos _).le

lemma small_density (v : Space → ℝ≥0∞) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < d → δ ≤ T → insertionCost v ρ T R < 1 := by
  have h : Continuous fun ρ => insertionCost v ρ δ R := by
    unfold insertionCost
    fun_prop
  have h0 : insertionCost v 0 δ R < 1 := by simp [insertionCost]
  obtain ⟨d,hd,ha⟩ := Metric.eventually_nhds_iff.mp (h.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨d,hd,fun ρ T hρ hr hT => lt_of_le_of_lt ?_ (ha (show dist ρ 0 < d by
    rwa [Real.dist_0_eq_abs,abs_of_pos hρ]))⟩
  have hu := strength_nn v
  have hp := hδ.trans_le hT
  unfold insertionCost
  gcongr

theorem dilute_ratio (hv : IsRepulsive v) {r R : ℝ}
    (hr : 0 < r) (h : r < critical) (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ T : ℝ, 0 < ρ → ρ < d → 0 < T → R * ρ ≤ r * thermal T →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ L : ℝ, max 1 (Real.sqrt (1/T)) ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L^3 →
        ∀ k ≤ N, torusPart v L T m j (N-k) ≤
          ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j N := by
  obtain ⟨δ,hδ,hb⟩ := block_ratio hv hr h
  obtain ⟨d,hd,hd'⟩ := small_density v hδ hR
  refine ⟨d,hd,fun ρ T hρ hdρ hT hτ => ?_⟩
  rcases lt_or_ge T δ with ht | ht
  · obtain ⟨C,hC,ht'⟩ := hb T hT ht
    refine ⟨C,T,hC,hT, fun L hL m j N hn k hk => ?_⟩
    obtain ⟨hl,hb'⟩ := max_le_iff.mp hL
    have hl' := one_pos.trans_le hl
    exact ht' L hl' ((Real.sqrt_le_iff).mp hb').2 m j N
      (hn.trans (mul_le_mul_of_nonneg_right hτ (by positivity))) k hk
  · let q := insertionCost v ρ T R
    have hq : 0 < q := cost_pos hρ hT hR
    refine ⟨1,-Real.log q,one_pos,neg_pos.mpr (Real.log_neg hq (hd' ρ T hρ hdρ ht)),
        fun L hL m j N hn k hk => ?_⟩
    rw [one_mul,neg_neg,mul_comm (Real.log _) _,Real.exp_nat_mul,Real.exp_log hq]
    exact ratio_many hv hρ (one_pos.trans_le ((max_le_iff.mp hL).1)) hT hR m j N hn k hk

end Bulk
