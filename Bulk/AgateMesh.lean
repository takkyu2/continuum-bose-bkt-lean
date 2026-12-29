module

public import Bulk.AgateScale
public import Bulk.AgateUniform

/-! # A common threshold for every winding event at a given spatial scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

variable [ThermalWindow] [Regime]

def Scope (b : ℕ) (δ R H ξ L₀ t : ℝ) : Prop :=
  ∀ ρ T : ℝ, 0 < ρ → 1/ρ < ξ → IsLow ρ T →
    ∀ (s : ℝ) (m n k l : ℕ) [NeZero n], b^l = k → 100 ≤ k → 0 < s → L₀ ≤ k*s →
      H ≤ s^2*energyScale ρ → s^2*energyScale ρ ≤ 4*H →
      ∀ gas : Matter ρ m, (∀ x, R/ρ < ‖x‖ → gas.core x = 0) →
      ρ*(k*s)^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*(k*s)^3 →
      ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ E, at_grid E gas.core (k*s) T m n (2^p-1)
        (t*(k*s)^3) (target δ n)

set_option maxHeartbeats 1000000 in
theorem mesh (hb : Base b) (hd : 0 < δ) (hd' : δ ≤ 1/100) (hR : 0 < R) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ ξ L₀ t : ℝ, 0 < ξ ∧ 0 < L₀ ∧ 0 < t ∧ Scope b δ R H ξ L₀ t := by
  obtain ⟨H₀,hH₀,hE⟩ := supply hd
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨B,c,C,D,κ,A,a,ξ,hK,hB8,hc,hcδ,hC,hD,hκ,hA,ha,hξ,he⟩ := hE H hH
  have hB : 1 ≤ B := by linarith
  have hH0 : 0 < H := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨Y,hY,hsieve⟩ := choose_marks hb (portion_pos hB) (portion_le B) hd hc hC
  have hYa := one_pos.trans_le hY.apos
  have hYp := hY.price
  obtain ⟨L₀,t,hL₀,ht₀,hdepth⟩ := scale hb hYp hH0
  obtain ⟨ε,he0,hcharge⟩ := separation Y.K hB hd
  obtain ⟨η,hη,hex⟩ := exists_separated Y.K (Y.p/16) (by positivity)
  obtain ⟨ξ',hξ',hz⟩ := Gap.choose_distance (Gap.possible hH0 hη B) hκ he0 hR
  let θ := min (Iris.rate D δ) (Y.p/4)
  have hθ : 0 < θ := lt_min (by unfold Iris.rate;positivity) (by positivity)
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd0⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const hθ)
  refine ⟨min ξ (min ξ' (1/(|d|+Y.a+8*D/δ))),max (boxLength H) L₀,t,by positivity,
    lt_max_of_lt_right hL₀,ht₀,fun ρ T hρ hρ1 hT => ?_⟩
  simp only [lt_min_iff] at hρ1
  obtain ⟨h1,h2,h3⟩ := hρ1
  rw [div_lt_div_iff₀ hρ (by positivity)] at h3
  have hD0 : 0 < 8*D/δ := by positivity
  have henv := he ρ T hρ h1 hT θ (hd0 ρ (by linarith [le_abs_self d]))
  obtain ⟨ζ,hz0,hz1,hze,hzk,hzr,hzd⟩ := hz ρ hρ h2
  intro s m n k l hn0 hk hk0 hs hL hKs hKs' gas hg hn hn'
  obtain ⟨hL',hL₁⟩ := max_le_iff.mp hL
  have h1s : 1 ≤ energyScale ρ := (by norm_num : (1:ℝ) ≤ 256).trans energyUnit_ge
  obtain ⟨hl,hl',hscl⟩ := hdepth k l s hk hs
    ((le_mul_of_one_le_right (sq_nonneg _) h1s).trans hKs') hL₁
  have hk' : 0 < k := by omega
  have : NeZero k := ⟨hk'.ne'⟩
  have hs1 : 1 ≤ s := by nlinarith [side_large (hK.trans hKs)]
  have hμ : Y.a ≤ ρ*s^3 := by
    exact le_trans (by linarith [abs_nonneg d] : Y.a ≤ ρ) (le_mul_of_one_le_right hρ.le (one_le_pow₀ hs1))
  have hm : 8*D ≤ δ*(ρ*s^3) := by
    have h₂ : 8*D/δ ≤ ρ := by linarith [abs_nonneg d]
    rw [div_le_iff₀' hd] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hρ.le (one_le_pow₀ hs1)) hd.le)
  obtain ⟨q₀,hq₀,hlow,hup⟩ := GridLower.exists_dyadic (by positivity : 0 < s^2/B)
    (GridLower.time_bound hK hB8 hT hKs')
  have hLk : (k:ℝ)*s/k = s := mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk'.ne')
  have hscale : IsScale ρ (k*s) H B k (1/T/2^q₀) := by
    refine ⟨hk',?_,?_,?_,?_⟩ <;> rw [hLk]
    · exact hKs
    · exact hKs'
    · exact hlow
    · rwa [mul_div_assoc]
  obtain ⟨p₀,hp₀⟩ := henv s m n k q₀ hL' gas hn hn' hscale
  refine ⟨max q₀ p₀,fun p hp E => ?_⟩
  obtain ⟨hpq,hpp⟩ := max_le_iff.mp hp
  obtain ⟨j,hj',hj,hstep⟩ := GridLower.steps_eq hq₀ hpq
  have hcast : (((2^p-1:ℕ):ℝ)+1) = 2^p := by rw [Nat.cast_sub Nat.one_le_two_pow];simp
  obtain ⟨hsec,hfair⟩ := hp₀ p hpp hpq j hj' hj ζ hz0 hz1 hzk
  have hv := gas.rep hρ
  have hT0 : 0 < T := hT.1
  have harm : ArmScale false gas.core k s (1/T/2^p) ζ B ε η m j := by
    refine Gap.arms gas hk0 hρ hη hB (by positivity)
      hs1 (by linarith [side_small (sq_nonneg s) hKs',sq_nonneg s] : s^2 ≤ 1024*H)
      ?_ ?_ hz0 hz1 (hze.trans (le_mul_of_one_le_right he0.le hs1)) hzd
      (fun y hy => hg y (hzr.trans_lt hy))
    · rw [hstep];exact hlow
    · rw [hstep,mul_div_assoc];exact hup
  rw [← hcast] at harm hfair
  refine weaken hv.measurable hT0 ?_ hscl
  exact arms E hY hsieve hl hl' hm hB hd hd' hD hcδ hθ.le (min_le_left _ _) (min_le_right _ _) hv hρ hT0 hj
    hn hk hs1 hz1 (hcharge ζ hz0 hz1 hze) hμ harm (hex gas.core k n m j s _ ζ B ε hv harm)
    hsec (hfair _ _ _)

end Bulk.Agate
