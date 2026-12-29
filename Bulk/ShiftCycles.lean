module

public import Bulk.ShiftLog
public import Bulk.ShiftFixed
public import Bulk.PinnedFixedCentral

/-! # Macroscopic cycles at all windings throughout a growing window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Pinned

theorem fixed_log {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ u a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < a ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let X := Real.sqrt (strength v*d)*L
      ∀ w : Fin 3 → ℤ, (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2 ≤ a*X*Real.log X →
        sectorCycles v L T n {w} u := by
  obtain ⟨d₁,u,K,hd₁,hu,hK,hE⟩ := fixed_events hv hi hA
  obtain ⟨d₂,a,c,C,hd₂,ha,hc,hC,hW⟩ := fixed_points hv hi hA
  refine ⟨min d₁ d₂,u,min (a^2) (1/C),by positivity,hu,by positivity,
    fun d T hd hd' hT ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd'
  obtain ⟨L₁,hL₁,hA⟩ := hE d T hd h₁ hT ht
  obtain ⟨L₂,_,hB⟩ := hW d T hd h₂ hT ht
  let D := K*(Real.sqrt (strength v))^3
  let b := Real.sqrt (strength v*d)
  let H := 1+d/(b*T)
  have hD : 0 < D := by unfold D;positivity
  have hb : 0 < b := by unfold b;positivity
  refine ⟨max (max L₁ L₂) (max 1 ((D/(c*Real.exp (-(C*H))))^2)/b),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),fun L n hL hl hn w hw => ?_⟩
  obtain ⟨hf,hx⟩ := max_le_iff.mp hL
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hf
  obtain ⟨hX,hdX⟩ := max_le_iff.mp ((div_le_iff₀' hb).mp hx)
  let r := Real.sqrt ((w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2)
  have he : r^2 = (w 0 : ℝ)^2 + (w 1 : ℝ)^2 + (w 2 : ℝ)^2 :=
    Real.sq_sqrt (by positivity)
  have hwi (i : Fin 3) : |(w i:ℝ)| ≤ r := by
    apply (sq_le_sq₀ (by positivity) (by unfold r;positivity)).mp
    rw [sq_abs,he]
    fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (w 0:ℝ),sq_nonneg (w 1:ℝ),sq_nonneg (w 2:ℝ)]
  obtain ⟨hr,hp⟩ := log_imp ha hc hC hD hX hdX (r:=r) (by rw [he];exact hw)
  refine hA L n hl₁ hl hn {w} ?_
  rw [one_sector]
  have e : K / (Real.sqrt d*L)^3 = D / (b*L)^3 := by
    unfold D b
    rw [Real.sqrt_mul hi.le,mul_assoc,mul_pow]
    field_simp
  rw [e]
  exact hp.trans (hB L n hl₂ hl hn r (Real.sqrt_nonneg _) hr w hwi)

end Bulk.RelayShift
