module

public import Bulk.ShoalBoxes
public import Bulk.ShoalDouble

/-! # Local deficit with an explicit dependence on the endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma enlarge (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (hd : 0 < d) (hd' : d ≤ 1)
    (o : Space) (S : Finset (Fin (n+1))) (hS : 32*d*D^3 ≤ S.card)
    (m : ℕ) (ht : 0 < t) (hs : √t ≤ L) (hD : √t ≤ D) (hb : 32 ≤ d*t*√t) (hu : t ≤ m) :
    Savings v L D t (rate v A R / 128 * d * t) (score v A R * d * t) o S := by
  have ha := rate_pos hc.pos hi R
  have hp := score_pos hc.pos hi R
  induction m generalizing t with
  | zero => simp at hu;linarith
  | succ m ih =>
    by_cases hl : 32 ≤ d*(t/2)*√(t/2)
    · have ht' := half_pos ht
      have h₁ : √(t/2) ≤ √t := Real.sqrt_le_sqrt (half_le_self ht.le)
      have h₂ : t/2 ≤ m := by
        push_cast at hu
        linarith [unit_time ht' hd' hl]
      have he := (ih ht' (h₁.trans hs) (h₁.trans hD) hl h₂).double hv hL
        ((Real.sqrt_pos.mpr ht).trans_le hD) ht' (by positivity)
      simpa only [show 2*(t/2) = t by ring,
        show 2*(rate v A R/128*d*(t/2)) = rate v A R/128*d*t by ring,
        show 2*(score v A R*d*(t/2)) = score v A R*d*t by ring] using he
    obtain ⟨k,hk,hk',hks⟩ := boxes ht hd hb hs hD S.card hS
    have hg := small_gain hv hc hi hr hL ((Real.sqrt_pos.mpr ht).trans_le hD)
      (unit_time ht hd' hb) hk hk' o S hks
    refine hg.weaken ((le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr ?_)
      ((div_le_iff₀ (Real.sqrt_pos.mpr ht)).mpr ?_)
    · linarith [mul_le_mul_of_nonneg_left (shorter ht hd (lt_of_not_ge hl)) ha.le]
    · linarith [mul_le_mul_of_nonneg_left hb hp.le]

end Bulk.Shoal
