module

public import Bulk.ReefReturn
public import Bulk.ShoalLocal

/-! # Tracking the last row of a trail when its first label is removed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

lemma distinct {π : Perm (Fin n)} (hi : fullTrail π k i) :
    Set.InjOn (fun r : ℕ => (π^r) i) ↑(range k) := by
  apply card_image_iff.mp
  rw [card_range]
  exact hi

lemma shorter {π : Perm (Fin n)} (hi : fullTrail π k i) (h : j ≤ k) :
    fullTrail π j i := by
  rw [fullTrail,trail,card_image_of_injOn ((distinct hi).mono (coe_subset.mpr (range_mono h))),
    card_range]

lemma next_pow (i : Fin n) (τ : Perm (Fin n)) (h : fullTrail τ k i) (hr : j < k) :
    (front i τ ^ (j+1)) 0 = ((τ^j) i).succ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : (τ^(j+1)) i ≠ i := by
      intro he
      have h' : (τ^(j+1)) i = (τ^0) i := by simpa using he
      exact Nat.succ_ne_zero _ (distinct h (mem_range.mpr hr)
        (mem_range.mpr (by omega)) h')
    rw [pow_succ' (front _ _),Perm.mul_apply,ih (by omega),front_succ,← Perm.mul_apply,
      ← pow_succ',if_neg hn]

lemma trail_front (i : Fin n) (τ : Perm (Fin n)) (k : ℕ) :
    fullTrail (front i τ) (k+1) 0 ↔ fullTrail τ k i := by
  have hz : 0 ∈ trail (front i τ) 0 (k+1) := by rw [trail_succ]; simp
  simp only [fullTrail,lower_card hz,lower_trail,Nat.add_right_cancel_iff]

def lastPos (π : Perm (Fin n)) (i : Fin n) (P Q : Vec Space n) : ℕ → Space
  | 0 => P i
  | j+1 => Q ((π^j) i)

def price (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (π : Perm (Fin n)) (k : ℕ) (i : Fin n)
    (P Q : Vec Space n) :=
  if fullTrail π k i then F (lastPos π i P Q k) else B

lemma price_front (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (i : Fin n) (τ : Perm (Fin n))
    (k : ℕ) (p : Space) (P : Vec Space n) (Q : Vec Space (n+1)) (hq : Q 0 = P i) :
    price B F (front i τ) (k+1) 0 (put p P) Q = price B F τ k i P (drop Q) := by
  by_cases h : fullTrail τ k i
  · rw [price,price,if_pos ((trail_front _ _ _).mpr h),if_pos h]
    cases k with
    | zero => simp [lastPos,hq]
    | succ k => rw [lastPos,lastPos,next_pow i τ h (by omega)];rfl
  simp [price,trail_front,h]

end Bulk.Lagoon
