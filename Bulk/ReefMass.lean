module

public import Bulk.ReefWeigh

/-! # A lower bound for the sum over choices of the initial label -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

def marked (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ) (π : Perm (Fin n))
    (i : Fin n) (P Q : Vec Space n) :=
  fee π k i * masked hv hL ht (trail π i k) P Q

theorem bulk_gain (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ {d L t : ℝ} {n k : ℕ} (hL : 0 < L) (ht : 0 < t),
    0 < d → d ≤ 1 → √t ≤ L → 32 ≤ d*t*√t → 1 ≤ k*(d*t) → d*L^3 ≤ ((n+1:ℕ):ℝ) →
    ∀ (π : Perm (Fin (n+1))) (P Q : Vec Space (n+1)),
    ENNReal.ofReal (1+b) * (((n+1:ℕ):ℝ≥0∞) * (Half.heat hv hL ht (n+1)).1 P Q) ≤
      ∑ i, marked hv hL ht k π i P Q := by
  obtain ⟨c,hc,hg⟩ := Bay.uniform hv hi
  let b := min (1/2) (c/4)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,min_le_left _ _,?_⟩
  intro d L t n k hL ht hd hd' hs hh hk hn π P Q
  have hu : 4*b ≤ k*(c*d*t) := by
    have he : b ≤ c/4 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_left hk hc.le]
  have hl : Fintype.card (Fin (n+1)) ≤ 2*(longRows π k).card →
      ENNReal.ofReal (1+c*d*t) * ((longRows π k).card*(Half.heat hv hL ht (n+1)).1 P Q) ≤
        ∑ i ∈ longRows π k, (release hv hL ht i).1 P Q := by
    intro h
    rw [Fintype.card_fin] at h
    exact hg hL ht hd hd' hs hh _ (hn.trans (by exact_mod_cast h)) _ _
  simpa only [marked,Fintype.card_fin] using weighed π k (by positivity : 0 ≤ c*d*t) hb.le
    (show b ≤ 1/2 from min_le_left _ _) hu
    (fun i => release_ge hv hL ht i P Q)
    (fun i => masked_count hv hL ht P Q (trail π i k))
    (fun i => masked_ge hv hL ht (trail π i k) P Q) hl

end Bulk.Reef
