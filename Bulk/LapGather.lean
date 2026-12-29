module

public import Bulk.LapCount
public import Bulk.ManySectors

/-! # Many separate winding cycles in one sample of a translated sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding

def several (r : ℕ) (y : ℝ) (π : Perm (Fin (n+1))) : Prop :=
  ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧
    ∀ i, y*(n+1) ≤ ((orbit π (I i)).card:ℝ)

def together (r : ℕ) (y : ℝ) {n : ℕ} : Event (n+1) :=
  fun π u => several r y π ∧ ∀ i, (∑ j ∈ orbit π i, u j) ≠ 0

theorem translated (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {w : Fin 3 → ℤ} (b : Fin 3 → ℤ)
    {y u : ℝ} {r : ℕ} (h : sectorCycles v L T n {w} u) (h' : sectorRanks r v L T n {w} y) :
    sectorCycles v L T n {w+(n+1) • b} u ∧ sectorRanks r v L T n {w+(n+1) • b} y := by
  have ht : 0 ≤ tiltCost L T (n+1) w b := (Real.exp_pos _).le
  have hs {a : ℝ} {F : Perm (Fin (n+1)) → ℝ}
      (hf : a * sectorMean v L T (n+1) {w} (fun _ => 1) ≤ sectorMean v L T (n+1) {w} F) :
      a * sectorMean v L T (n+1) {w+(n+1) • b} (fun _ => 1) ≤
        sectorMean v L T (n+1) {w+(n+1) • b} F := by
    rw [boost_single hv hL hT (Nat.succ_pos _),boost_single hv hL hT (Nat.succ_pos _),
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left hf ht
  exact ⟨⟨hs h.1,hs h.2⟩,hs h'⟩

lemma gather (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {w b : Fin 3 → ℤ} {y q e : ℝ} {r : ℕ} (h : sectorRanks r v L T n {w} y)
    (he : Winding.prob v L T (slice (n:=n+1) w (running L q b)) ≤
      e * windProb v L T (n+1) w) (hq : q < L) (hb : b ≠ 0) :
    (y-e) * windProb v L T (n+1) w ≤
      Winding.prob v L T (slice (n:=n+1) w (together r y)) := by
  have hs : y * windProb v L T (n+1) w ≤ Winding.prob v L T
      (slice (n:=n+1) w (fun π _ => several r y π)) := by
    rw [slice_perm,← Winding.mass_one]
    refine le_trans h (le_of_eq ?_)
    congr 1
    funext π
    unfold several
    by_cases ha : ∃ I : Fin r → Fin (n+1), (∀ i j, i ≠ j → ¬π.SameCycle (I i) (I j)) ∧
      ∀ i, y*(n+1) ≤ ((orbit π (I i)).card:ℝ) <;> simp only [ha,if_true,if_false]
  have hh : Winding.prob v L T (slice (n:=n+1) w (fun π _ => several r y π)) ≤
      Winding.prob v L T (slice (n:=n+1) w (together r y)) +
      Winding.prob v L T (slice (n:=n+1) w (running L q b)) := by
    apply prob_subadditive hv hL hT
    intro π u h
    by_cases he : running L q b π u
    · exact .inr ⟨h.1,he⟩
    exact .inl ⟨h.1,h.2,every hL he hq hb⟩
  linarith

end Bulk.Lap
