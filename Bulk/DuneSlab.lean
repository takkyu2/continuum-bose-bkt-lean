module

public import Bulk.BasinSlab
public import Bulk.ReefPhysical
public import Bulk.CurrentPrior

/-! # Chemical potential control on both sides of the chosen number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

lemma slabs (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ d₀ A δ : ℝ, 0 < d₀ ∧ 0 < A ∧ 0 < δ ∧
      ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → critical*(√T)^3 ≤ d/4 →
        ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, d*L^3/2 ≤ N → (N:ℝ) ≤ 2*d*L^3 →
          Slab (A*(d*(1/T))) (δ*(d*(1/T))) N (Surf.Z v L T) := by
  obtain ⟨d₀,c,hd₀,hc,hc'⟩ := Reef.uniform_chemical hv hi (ε:=1/2) (by norm_num) (by norm_num)
  let δ := c/32
  let A := 6*strength v + 8*δ
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨d₀/4,A,δ,by positivity,by unfold A;positivity,hδ,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨L₀,hL₀,h⟩ := hc' (d/2) (4*d) T 1 (by positivity) (by linarith)
    (by linarith) hT one_pos (by linarith)
  filter_upwards [eventually_ge_atTop L₀,Shore.activity hv hi (show 0 < 2*d by positivity) hT]
    with L hL ha
  intro N hN hN'
  have hl : 0 < L := zero_lt_one.trans_le (hL₀.trans hL)
  have hp := Tag.partition_pos hv hl hT
  refine ⟨by positivity,?_,ENNReal.ofReal_pos.mpr (hp _),ENNReal.ofReal_ne_top,?_,?_⟩
  · unfold A
    linarith [show 0 < strength v*(d*(1/T)) by positivity]
  · intro j hj
    have he : A*(d*(1/T))-8*(δ*(d*(1/T))) = 3*(2*d*strength v/T) := by unfold A;ring
    have hh := ha j ((Nat.cast_le.mpr hj).trans hN')
    rw [he,fac,Surf.Z,Surf.Z,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hp _)).mp hh)
  · intro j hj hj'
    have hl₁ : d/2*L^3 ≤ ((j+1:ℕ):ℝ) := by
      linarith [show (N:ℝ) ≤ ((j+1:ℕ):ℝ) by exact_mod_cast (by omega : N ≤ j+1)]
    have hl₂ : ((j+1:ℕ):ℝ) ≤ 4*d*L^3 := by
      linarith [show ((j+1:ℕ):ℝ) ≤ 2*(N:ℝ) by exact_mod_cast hj']
    obtain ⟨h₁,h₂,h₃,_⟩ := h L j hL hl₁ hl₂
    have hg := (le_div_iff₀ (by positivity : 0 < L^3)).mpr hl₁
    have he : Real.exp (16*(δ*(d*(1/T)))) ≤ Shore.den v L T j / Shore.den v L T (j+1) := by
      apply (Real.le_log_iff_exp_le (div_pos h₁ h₂)).mp
      rw [← mul_le_mul_iff_right₀ hT]
      refine le_trans ?_ h₃
      rw [show T*(16*(δ*(d*(1/T)))) = c*(d/2) by unfold δ;field_simp <;> ring]
      exact mul_le_mul_of_nonneg_left hg hc.le
    rw [fac,Surf.Z,Surf.Z,← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₂).mp he)

end Bulk.Dune
