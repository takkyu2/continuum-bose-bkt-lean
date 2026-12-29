module

public import Bulk.BayPartition

/-! # A lower bound proportional to density times inverse temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open RareArms Chessboard

variable {d : ℝ}

lemma grow (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (hd : 0 < d) (hd' : d ≤ 1)
    (S : Finset (Fin (n+1))) (hS : d * L^3 ≤ 2*S.card)
    (b : ℕ) (ht : 0 < t) (hs : √t ≤ L) (hb : 32 ≤ d*t*√t) (hu : t ≤ b) :
    Gain hv hL ht S (rate v A R / 128 * d * t) := by
  have ha := rate_pos hc.pos hi R
  induction b generalizing t with
  | zero => simp at hu; linarith
  | succ b ih =>
    by_cases hl : 32 ≤ d*(t/2)*√(t/2)
    · have ht' := half_pos ht
      have h₁ : √(t/2) ≤ L := (Real.sqrt_le_sqrt (half_le_self ht.le)).trans hs
      have h₂ : t/2 ≤ b := by
        push_cast at hu
        linarith [unit_time ht' hd' hl]
      have he := (ih ht' h₁ hl h₂).double (by positivity)
      simpa only [show 2*(t/2) = t by ring,
        show 2*(rate v A R/128*d*(t/2)) = rate v A R/128*d*t by ring] using he
    obtain ⟨k,hk,hk',hks⟩ := choose_boxes ht hd hb hs S.card hS
    have hg := torus_gain hv hc hi hr hL (unit_time ht hd' hb) hk hk' S hks
    refine hg.mono ((le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (shorter ht hd (lt_of_not_ge hl)) ha.le]

theorem uniform (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d L t : ℝ} {n : ℕ} (hL : 0 < L) (ht : 0 < t), 0 < d → d ≤ 1 →
      √t ≤ L → 32 ≤ d*t*√t → ∀ S : Finset (Fin (n+1)), d*L^3 ≤ 2*S.card →
      Gain hv hL ht S (c*d*t) := by
  obtain ⟨A,hc⟩ := cover hv
  obtain ⟨R,_,hr⟩ := hv.finite_range
  exact ⟨rate v A R / 128,div_pos (rate_pos hc.pos hi _) (by norm_num),
    fun {_ _ t _} hL ht hd hd' hs hb S hS =>
      grow hv hc hi hr hL hd hd' S hS ⌈t⌉₊ ht hs hb (Nat.le_ceil _)⟩

end Bulk.Bay
