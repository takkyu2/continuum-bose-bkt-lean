module

public import Bulk.ReefBand

/-! # A local window for the lower and upper coefficient bounds -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
variable {D d₀ θ x η δ : ℝ}

def NearDensity (v : Space → ℝ≥0∞) (T a η s x L : ℝ) :=
  ∀ n : ℕ, x ≤ ((n+1:ℕ):ℝ) / L^3 → ((n+1:ℕ):ℝ) / L^3 ≤ x+s →
    a/2 * (((n+1:ℕ):ℝ)/L^3) ≤ mu v L T n ∧
      mu v L T n ≤ (2 * strength v + η) * (((n+1:ℕ):ℝ)/L^3)

lemma on_interval (hv : IsRepulsive v) (hT : 0 < T) (ha : 0 < a)
    (he : 0 < η) (hx : 0 < x) (hs : 0 < s) (hs' : s ≤ x)
    (hc : 2*s*strength v ≤ η*x/2) (h : Shelf v x T a) :
    ∀ᶠ L : ℝ in atTop, NearDensity v T a η s x L := by
  obtain ⟨z,hz,hz',_,hcap⟩ := Bath.chemical hv (add_pos hx hs) hT
  obtain ⟨K,hK,hu⟩ := hcap (η*x/2) (by positivity)
  filter_upwards [h,eventually_ge_atTop K] with L hl hL n hn hn'
  have hL' := one_pos.trans_le (hK.trans hL)
  have hm := (div_le_iff₀ (by positivity : 0 < L^3)).mp hn'
  have hb := (le_div_iff₀ (by positivity : 0 < L^3)).mp hn
  have hd := hm.trans (mul_le_mul_of_nonneg_right (show x+s ≤ 2*x by linarith) (by positivity))
  constructor
  · refine le_trans ?_ (hl n hb hd)
    nlinarith [mul_le_mul_of_nonneg_left hn' ha.le,
      mul_le_mul_of_nonneg_left hs' ha.le]
  have hu' := (hu L n hL hm).2.2
  have ht := mul_nonpos_of_nonneg_of_nonpos hT.le (Real.log_nonpos hz.le hz')
  have hI := strength_nn v
  refine hu'.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hn hI,mul_le_mul_of_nonneg_left hn he.le]

lemma size_interval (hi : 0 < strength v) (he : 0 < η) (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ s ≤ d ∧ 2*s*strength v ≤ η*d/2 := by
  let s := min d (η*d/(4*strength v))
  have hs : s ≤ η*d/(4*strength v) := min_le_right _ _
  exact ⟨s,by unfold s; positivity,min_le_left _ _,by linarith [(le_div_iff₀ (by positivity)).mp hs]⟩

end Bulk.Reef
