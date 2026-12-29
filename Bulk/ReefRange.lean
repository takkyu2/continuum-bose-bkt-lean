module

public import Bulk.ReefMiddle
public import Bulk.RatioChemical

/-! # Matching three temperature ranges at a fixed reference density -/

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

def mu (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :=
  T*Real.log (realZ v L T n / realZ v L T (n+1))

lemma below_one (hd : d ≤ critical) (hT : 0 < T) (hs : critical*(√T)^3 ≤ d) : T ≤ 1 := by
  have h : (√T)^3 ≤ 1 := le_of_mul_le_mul_left
    ((hs.trans hd).trans_eq (mul_one _).symm) critical_pos
  by_contra! ht
  have hh : 1 < √T := by nlinarith [Real.sq_sqrt hT.le,Real.sqrt_nonneg T]
  exact h.not_gt (one_lt_pow₀ hh (by decide))

def Shelf (v : Space → ℝ≥0∞) (d T a : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
    a*d ≤ mu v L T n

lemma Shelf.mono (h : Shelf v d T a) (hd : 0 < d) (hle : b ≤ a) : Shelf v d T b := by
  filter_upwards [h] with L hl n hn hn'
  exact (mul_le_mul_of_nonneg_right hle hd.le).trans (hl n hn hn')

theorem fixed (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) (he' : ε < 1) :
    ∃ d₀ a : ℝ, 0 < d₀ ∧ 0 < a ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
      critical*(√T)^3 ≤ (1-ε)*d → Shelf v d T a := by
  obtain ⟨d₁,a,_,hd₁,ha,_,h₁⟩ := AddOne.chemical hv hi (show (0:ℝ) < 1 by norm_num)
  obtain ⟨θ,b,hθ,hb,h₂⟩ := middle hv hi
  obtain ⟨c,hc,h₃⟩ := Cove.chemical hv hi he he'
  refine ⟨min d₁ (min 1 critical),min a (min b (c*θ)),
    lt_min hd₁ (lt_min one_pos critical_pos),by positivity,?_⟩
  intro d T hd h hdT hexc
  obtain ⟨hd₁,hd'⟩ := le_min_iff.mp h
  have hT := below_one (le_min_iff.mp hd').2 hdT (hexc.trans (by nlinarith))
  rcases le_total T d with hl|hl
  · refine Shelf.mono (a:=a) ?_ hd (min_le_left _ _)
    obtain ⟨K,_,hr⟩ := h₁ d T hd hd₁ hdT (by simpa using hl)
    filter_upwards [eventually_ge_atTop K] with L hL n hn hn'
    push_cast at hn hn'
    have hn₀ : d*L^3/2 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    obtain ⟨hp,hq,hg,_⟩ := hr L n hL hn₀ hn'
    rw [mu,realZ,realZ,Real.log_div hp.ne' hq.ne']
    linarith
  rcases le_total ((√T)^3) (θ*d) with hs|hs
  · refine Shelf.mono (a:=b) ?_ hd ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨K,_,hr⟩ := h₂ d (2*d) T hd (le_min_iff.mp hd').1 (by linarith) hl hs
    filter_upwards [eventually_ge_atTop K] with L hL n hn hn'
    exact hr L n hL hn hn'
  refine Shelf.mono (a:=c*θ) ?_ hd ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,_,hr⟩ := h₃ d (2*d) T hd (by linarith) hdT hT hexc
  filter_upwards [eventually_ge_atTop K] with L hL n hn hn'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs hc.le).trans (hr L n hL hn hn').2.2

end Bulk.Reef
