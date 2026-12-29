module

public import Bulk.BasinCollect

/-! # An exponential lower-tail estimate at the prescribed particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}
open Rivulet

variable {r C D A u α : ℝ}

lemma back (w : Winner x a N n Y) (hz : Slab x a N Z) (he : U * Y n ≤ Z n) :
    U * Y N ≤ Z N := by
  have hh := w.high N (by omega)
  rw [paid_zero] at hh
  refine (mul_le_mul_right hh _).trans (le_trans ?_ (hz.middle w.cap))
  unfold paid
  rw [mul_left_comm U]
  exact mul_le_mul_right he _

theorem negative (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (c : Cost hv hL hT q i s ε x a b r D C A α u)
    (hz : Slab x a N (Surf.Z v L T)) (hN : 4 ≤ N) (hk : 2*(i*q) ≤ N)
    (hf : Measurable f) (hp : ∀ p u, f (p+period L u) = f p)
    (h₀ : ∀ p, 0 ≤ f p) (h₁ : ∀ p, f p ≤ 1) (O : Fin m → Space)
    (hc : ∀ j, Shape v L T s ε (O j) q i)
    (hs : ∀ p, ∑ j, disk L (4*Brook.radius s) (O j) p ≤ ENNReal.ofReal (f p)) :
    fac (a*(m*(u*r))) * laplace v L T (-a) f N ≤ Surf.Z v L T N := by
  have ha := hz.positive.le
  have hm := red_mass hv hL hT ha h₀ h₁
  obtain ⟨n,hn,hnk⟩ := get_winner hz (fun j => (hm j).1) (hm N).2 hN hk
  have hg (j : Fin m) := winner_load (hc j) c (red_meas hf a) (red_per hp a)
    (red_le ha h₀) (red_ge ha h₁) hn hnk
  rw [← red_total]
  exact back hn hz (remove_many hv hL hT ha (mul_pos c.goal c.radius).le hf h₀ O hs hg)

end Bulk.Basin
