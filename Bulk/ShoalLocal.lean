module

public import Bulk.ShoalShift
public import Bulk.ShoalRadius

/-! # An excess of labels in a local ball forces a gain for an average deletion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def Local {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (a C : ℝ) :=
  ∀ {d L t s : ℝ} {n : ℕ} (hL : 0 < L) (ht : 0 < t), 0 < d → d ≤ 1 →
    √t ≤ L → √t ≤ s → 32 ≤ d*t*√t → d*t ≤ 1 →
    ∀ (o : Space) (S : Finset (Fin (n+1))) (P Q : Vec Space (n+1)), C*d*s^3 ≤ S.card →
      (∀ i ∈ S, Inside L s o (P i)) → (∀ i ∈ S, Inside L s o (Q i)) →
      ENNReal.ofReal (1+a*(d*t)) * (S.card * (Half.heat hv hL ht (n+1)).1 P Q) ≤
        ∑ i ∈ S, (release hv hL ht i).1 P Q

theorem localized (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧ Local hv a C := by
  obtain ⟨A,hc⟩ := cover hv
  obtain ⟨R,_,hr⟩ := hv.finite_range
  let a := rate v A R/256
  have ha : 0 < a := div_pos (rate_pos hc.pos hi _) (by norm_num)
  have ha' : a ≤ 1 := by
    have hh : rate v A R ≤ 1 := min_le_left _ _
    unfold a;linarith
  obtain ⟨K,hK,hw⟩ := radius ha (score_pos hc.pos hi R) stretch_pos
  have hK' := zero_lt_one.trans_le hK
  refine ⟨a,32*K^3,ha,ha',by positivity,?_⟩
  intro d L t s n hL ht hd hd' hl hs hb hu o S P Q hS hp hq
  have hs' := (Real.sqrt_pos.mpr ht).trans_le hs
  have hD : √t ≤ K*s := hs.trans (le_mul_of_one_le_left hs'.le hK)
  have hS' : 32*d*(K*s)^3 ≤ S.card := by rw [mul_pow];linarith
  have h := enlarge hv hc hi hr hL hd hd' o S hS' ⌈t⌉₊ ht hl hD hb (Nat.le_ceil _)
  obtain ⟨u,he⟩ := lifts P S hp
  obtain ⟨w,hf⟩ := lifts Q S hq
  have hg := shifted hv hL ht hl (by positivity) hs he hf h
  simp_rw [shift_heat,shift_free,mul_assoc (score v A R),
    show rate v A R/128*d*t = 2*a*(d*t) by unfold a;ring] at hg
  have hu' : a*(d*t) ≤ 1 := (mul_le_of_le_one_left (by positivity) ha').trans hu
  exact absorb_local (by finiteness) (hw hs' (by positivity) hu') hg

end Bulk.Shoal
