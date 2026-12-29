module

public import Bulk.ShoalSum

/-! # Choosing separate lifts for the two endpoints of every label -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

abbrev Move (n : ℕ) := Fin n → Fin 3 → ℤ

lemma shift_second (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (P Q : Vec Space n) (w : Move n) :
    (Half.heat hv hL ht n).1 P (shiftAt L Q w) = (Half.heat hv hL ht n).1 P Q := by
  rw [heat_sum,heat_sum]
  conv_rhs => rw [← (Equiv.addLeft w).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [shiftAt,Equiv.coe_addLeft,Pi.add_apply,period_add,add_assoc]

lemma shift_heat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (P Q : Vec Space n) (u w : Move n) :
    (Half.heat hv hL ht n).1 (shiftAt L P u) (shiftAt L Q w) = (Half.heat hv hL ht n).1 P Q := by
  rw [shift_second,← shift_second hv hL ht (shiftAt L P u) Q u,heat_sum,heat_sum]
  refine tsum_congr fun g => ?_
  have he : (fun l => shiftAt L Q u l + period L (g l)) =
      shiftAt L (shiftAt L Q g) u := by funext l; unfold shiftAt;abel
  rw [he]
  exact (shift_inv hv hL ht).inv (Multiplicative.ofAdd u) P (shiftAt L Q g)

lemma shift_free (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (P Q : Vec Space (n+1)) (u w : Move (n+1)) (i : Fin (n+1)) :
    (release hv hL ht i).1 (shiftAt L P u) (shiftAt L Q w) = (release hv hL ht i).1 P Q := by
  have he (X : Vec Space (n+1)) (z : Move (n+1)) :
      Bay.rest i (shiftAt L X z) = shiftAt L (Bay.rest i X) (Bay.rest i z) := rfl
  rw [release_val,release_val,he,he,shift_heat]
  unfold shiftAt
  rw [pheat_sub_add_period]
  exact congrArg (fun z => z * (Half.heat hv hL ht n).1 (Bay.rest i P) (Bay.rest i Q)) (periodic_pheat_sub L t (Q i) (u i) (P i))

def Inside (L s : ℝ) (o p : Space) := torusNorm L (p-o) < s

lemma lifts (P : Vec Space n) (S : Finset (Fin n)) (h : ∀ i ∈ S, Inside L s o (P i)) :
    ∃ u : Move n, ∀ i ∈ S, ‖shiftAt L P u i-o‖ ≤ s := by
  have hs : ∀ i, ∃ w, i ∈ S → ‖P i + period L w-o‖ ≤ s := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨w,hw⟩ := Choice.exists_norm_lt (h i hi)
      exact ⟨w,fun _ => by rw [add_sub_right_comm];exact hw.le⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose u hu using hs
  exact ⟨u,hu⟩

end Bulk.Shoal
