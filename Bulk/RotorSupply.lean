module

public import Bulk.RotorPrice
public import Bulk.RotorCount

/-! # The number of available flips on a sufficiently fine time mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal
open Bulk.Cut Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma supply {ρ p q D δ ξ : ℝ} {b t M k₁ k₂ R : ℕ}
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D) (hR : 1 ≤ R)
    (hp : 0 < p) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (he : (t:ℝ)*(4*b*δ) ≤ 1/2)
    (hmask : ∀ (k : ℕ) [NeZero k], k₁ ≤ k → Protected k M p q δ)
    (hfac : ∀ k : ℕ, k₂ ≤ k → ∀ s D : ℝ, 1 ≤ s → s ≤ D →
      ∃ m : ℕ, 4 ≤ m ∧ 1-δ ≤ factor (k/6) (2*m) ∧
        speed R D * (k*s) ≤ m ∧ (m:ℝ) ≤ k*s)
    (ha : ∀ r : ℕ, 1/T ≤ (r:ℝ) → t ≤ r ∧
      ∀ (a L : ℝ) (m : ℕ), 0 < a → 0 < L → a*L ≤ m → (m:ℝ) ≤ L →
        (a*ξ/4)*(ρ*L/T) ≤ (t*(m*b):ℕ) ∧ ((t*(m*b):ℕ):ℝ) ≤ ρ*L/T)
    (h : Available v ρ L T m j n M b (max k₁ k₂) p q 1 D) :
    ∃ l : ℕ, 4 ≤ l ∧ (speed R D * ξ/4)*(ρ*L/T) ≤ l ∧ (l:ℝ) ≤ ρ*L/T ∧
      ∀ (z : Space), Function.Injective (code z) → ∀ f, Cost z (2*l) f →
        ENNReal.ofReal (1/2:ℝ) * diagonal v L T m j (n+1) (fun _ => 1) ≤
          diagonal v L T m j (n+1) (fun x => f (projected z x)) := by
  obtain ⟨k,inst,s,r,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,hsD,_,hβ,_,_,hrj,_,hj,w,hw,hrare⟩ := h
  rw [mul_one] at hβ
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨d,hd4,hf,hl,hu⟩ := hfac k hk₂ s D hs hsD
  obtain ⟨htr,hcount⟩ := ha r hβ
  have hsp : 0 < speed R D := by unfold speed;positivity
  obtain ⟨h₁,h₂⟩ := hcount _ _ _ hsp hL hl hu
  have hl4 := hd4.trans ((Nat.le_mul_of_pos_right d hb).trans
    (Nat.le_mul_of_pos_left (d*b) ht))
  have htj := le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (j'+1) htr)) hrj
  refine ⟨t*(d*b),hl4,h₁,h₂,fun z hz f hc => ?_⟩
  rw [show 2*(t*(d*b))=t*(2*d*b) by ring] at hc
  exact rotor_grid hv hs hT hj ht htj hd.le hd1 hp.le hb he (hmask k hk₁) hw hrare z hz
    (by omega : 1 ≤ 2*d) hf hc

end Bulk.Roll
