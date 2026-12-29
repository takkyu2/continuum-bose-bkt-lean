module

public import Bulk.RibbonTune
public import Bulk.RibbonTail

/-! # A single bound on the convex tests throughout a thermal window -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Filter Topology Half Fugacity
open scoped ENNReal
variable {v : Space → ℝ≥0∞} {x η ε q L r : ℝ} {k B n : ℕ}

lemma free_ratio (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ p in near x, partZ 0 p.L (p.n+1) / partZ p.v p.L (p.n+1) ≤
      Real.exp (ε*((p.n+1:ℕ):ℝ)) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := Warm.pressure (2*x) he
  filter_upwards [legal,period_lim.eventually (eventually_ge_atTop K),
    weak.eventually_le_const hδ,dense.eventually_le_const (show x < 2*x by linarith)]
    with p hp hl hi hd
  have hL := one_pos.trans_le hp.2
  exact (div_le_iff₀ (partZ_pos hp.1 hL _)).mpr
    (h p.v p.L (p.n+1) hp.1 hl hi ((div_le_iff₀ (by positivity : 0 < p.L^3)).mp hd))

lemma free_cost (he : 0 < ε) {m N : ℕ} {a : ℝ} (hm : q/2*N ≤ (m:ℝ))
    (h : a ≤ Real.exp (ε*(q/2)*N)) :
    16 * Real.exp (-(2*ε*m)) * Real.exp ε ^ m * a ≤ 16 := by
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← Real.exp_nat_mul,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_of_le_one_right (by norm_num)
  exact Real.exp_le_one_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hm he.le])

lemma chosen_window (hx : 0 < x) (he : 0 < ε) (hη : 0 < η) (hk : 0 < k) (hB : B ≤ k)
    (h₁ : cost η ≤ Real.exp ε) (h₂ : cost η ^ 2 ≤ Real.exp ε)
    (hq : 0 < q) (hK : k*q = ε) (hwidth : 32 ≤ ε*q*x*width η k ^ 3)
    (hv : IsRepulsive v) (hl : width η k ≤ L) (hd : x/2 * L^3 ≤ ((n+1:ℕ):ℝ))
    (hc : k ≤ ε*((n+1:ℕ):ℝ))
    (hs : 1 ≤ ε^2 * (q/2*((n+1:ℕ):ℝ))) (ht : 17 ≤ ε * (q/2*((n+1:ℕ):ℝ)))
    (hz : partZ 0 L (n+1) / partZ v L (n+1) ≤ Real.exp (ε*(q/2)*((n+1:ℕ):ℝ)))
    (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hmass : expect v L (n:=n+1) (fun π => extraMass π B r) ≤ 3*ε)
    (P : Finset (Fin (n+1))) (hp : 0 < P.card)
    (hm : q/2*((n+1:ℕ):ℝ) ≤ (P.card:ℝ)) (hm' : (P.card:ℝ) ≤ q*((n+1:ℕ):ℝ))
    (f : ℝ → ℝ) (hf : Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t*f t)) :
    tagMean v L 1 n (fun j => f (j/((n+1:ℕ):ℝ))) ≤ primitive f r + 41*ε := by
  have hw := width_pos hη hk
  have hL := hw.trans_le hl
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hm he.le)
  have hh := finite hv hL hk hp hη (Real.one_le_exp_iff.mpr he.le) h₁ h₂ hB hf hg hr he hs' (2*ε*P.card)
  have hbin := bin_cost hx he hq hw hwidth hl hd hm
  have hc' := sample_error he hK hc hp hm'
  have hh' := mul_le_mul_of_nonneg_left (add_le_add hmass hc') (Nat.cast_nonneg (α:=ℝ) P.card)
  apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ) by positivity)
  linarith only [hh,hbin,ht',hh',free_cost he hm hz]

lemma uniform_window (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ p in near x, ∀ f : ℝ → ℝ, Probe f →
    ConvexOn ℝ (Set.Icc 0 1) (fun t => t*f t) →
    tagMean p.v p.L 1 p.n (fun j => f (j/((p.n+1:ℕ):ℝ))) ≤ primitive f (escapedPart x) + ε := by
  let d := min (ε/41) 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,hB⟩ := short_excess hx hd
  obtain ⟨η,hη,h₁,h₂⟩ := tune hd
  obtain ⟨k,hk,hk',q,hq,hu,hK,hw⟩ := duration hx hd (min_le_right _ _) hη B
  have hN := population hx
  have hm := hN.const_mul_atTop (half_pos hq)
  filter_upwards [legal,hB,free_ratio hx (mul_pos hd (half_pos hq)),
    period_lim.eventually (eventually_ge_atTop (width η k)),
    dense.eventually_const_le (half_lt_self hx),
    (hN.const_mul_atTop hd).eventually (eventually_ge_atTop (k:ℝ)),
    (hm.const_mul_atTop (pow_pos hd 2)).eventually (eventually_ge_atTop 1),
    (hm.const_mul_atTop hd).eventually (eventually_ge_atTop 17),
    (hN.const_mul_atTop hq).eventually (eventually_ge_atTop 2)]
    with p hp ht hz hl hρ hs hA hC hD
  obtain ⟨P,hp',hm,hm'⟩ := choose_sample hq hu hD
  have hL := one_pos.trans_le hp.2
  have hc := (le_div_iff₀ (by positivity : 0 < p.L^3)).mp hρ
  intro f hf hg
  exact (chosen_window hx hd hη hk hk' h₁ h₂ hq hK hw hp.1 hl hc hs hA hC hz
    (escaped_unit hx) ht P hp' hm hm' f hf hg).trans (add_le_add le_rfl
      (by linarith [show d ≤ ε/41 from min_le_left _ _]))

end Bulk.Ribbon
