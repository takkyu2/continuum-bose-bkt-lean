module

public import Bulk.PinnedMean
public import Bulk.PinnedSector
public import Bulk.ManyLong

/-! # Conditional probability of r simultaneous macroscopic cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas (orbit)

def sectorRanks (r : ℕ) (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ)
    (E : Set (Fin 3 → ℤ)) (d : ℝ) : Prop :=
  let Q := sectorMean v L T (n+1) E
  d * Q (fun _ => 1) ≤ Q (fun π =>
    if ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧
      ∀ i, d*(n+1) ≤ ((orbit π (I i)).card:ℝ) then 1 else 0)

namespace Many

open Pinned Flock

theorem from_length (r : ℕ) [NeZero r] {n : ℕ} {v : Space → ℝ≥0∞} {L T d : ℝ} {E : Event}
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d)
    (h : prob E v L T (n+1) * (2*d*(n+1)) ≤ value E v L T (n := n+1) (lengthAt r)) :
    sectorRanks r v L T n E d := by
  let a := d*(n+1)
  let f := fun π : Perm (Fin (n+1)) => Wire.mark (Flock.crowded r π a)
  have ha : 0 ≤ a := by unfold a;positivity
  have hh := h.trans (mono E hv hL hT (G := fun π => a + ((n:ℝ)+1) * f π)
    (fun π => by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using length_if r π ha))
  have he : value E v L T (n := n+1) (fun _ => a) = a * prob E v L T (n+1) := by
    simpa only [mul_one,prob] using scale E v L T a (fun _ : Perm (Fin (n+1)) => 1)
  rw [Pinned.add E v L T (fun _ => a) (fun π => ((n:ℝ)+1) * f π),
    he,scale E v L T ((n:ℝ)+1) f] at hh
  have hb : d * prob E v L T (n+1) ≤ value E v L T f := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    unfold a at hh
    linarith only [hh]
  unfold sectorRanks
  dsimp only
  refine hb.trans ?_
  change value E v L T f ≤ value E v L T (fun π : Perm (Fin (n+1)) =>
    if ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧
      ∀ i, d*(n+1) ≤ ((orbit π (I i)).card:ℝ) then 1 else 0)
  refine mono E hv hL hT fun π => ?_
  by_cases h₀ : Flock.crowded r π a
  · exact (Wire.mark_true h₀).trans_le (ite_eq_left h₀).symm.le
  exact (Wire.mark_false h₀).trans_le (ite_eq_right h₀).symm.le

theorem ranked_sectors (r : ℕ) [NeZero r] {V R ω : ℝ} (Θ : ℝ) (hV : 0 < V) (hR : 0 < R) (hw : 0 < ω) :
    ∃ ρ₀ d C : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ R ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          ∀ E : Event, 2 * Surge.shock (L/C) ≤ prob E v L T (n+1) →
            sectorRanks r v L T n E d := by
  obtain ⟨ρ₀,c,C,hρ₀,hc,hC,h⟩ := ranked_long r Θ hV hR hw
  let d := seed r*c/2
  have hs := seed_pos r
  have hd : 0 < d := by unfold d; positivity
  refine ⟨ρ₀,d,C,hρ₀,hd,hC,fun ρ hρ v hnar height T ht => ?_⟩
  obtain ⟨L₀,hL₀,hL⟩ := h ρ hρ v hnar height T ht
  refine ⟨max 4 L₀,lt_max_of_lt_left (by norm_num),fun n L hl hn hm E hE => ?_⟩
  obtain ⟨_,hl⟩ := max_le_iff.mp hl
  refine from_length r hnar.rep (hL₀.trans_le hl) ht.1 hd ?_
  have hb := mul_le_mul_of_nonneg_left (hL n L hl hn hm E hE) hs.le
  rw [← scale] at hb
  simp_rw [ranked_eq] at hb
  unfold d
  linarith only [hb]

end Many

end Bulk
