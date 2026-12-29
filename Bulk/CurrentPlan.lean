module

public import Bulk.CurrentLoad
public import Bulk.CurrentAbsorb

/-! # An upper bound for all sufficiently small exponential wells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

lemma at_start (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (s : ℝ) (n : ℕ) (o : Space) :
    loadAt hv hL ht W s n o ≤ ((n+1:ℕ):ℝ≥0∞)*total v L t W (n+1) := by
  rw [loadAt,← inspected_eq hv hL ht hW s o 0 measurable_const,
    ← mean_weight,← mean_const L _ (weight_meas hv hL ht hW (n+1))]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [sample_0,weight,mul_left_comm (factors _ _)]
  apply mul_le_mul_left
  have he := card_le_univ (starts L s o P)
  rw [Fintype.card_fin] at he
  exact_mod_cast he

structure Plan (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (s ε : ℝ) (k : ℕ) (u H U B M : ℝ≥0∞) : Prop where
  rule : Rule hv hL ht s u H
  radius : 0 < s
  steps : 0 < k
  gap : H ≠ 0
  short : k*u ≤ 2*B
  height : 1 ≤ U
  fin : U ≠ ∞
  gain : k*u ≠ 0
  limit : k*u ≠ ∞
  fit : (k:ℝ≥0∞) ≤ M
  capacity : 4*H ≤ M
  budget : ENNReal.ofReal (64*s^3)*((B+1)*turns L t k 0 0) ≤ M
  strong : 16*U^(k+1) ≤ k*u
  width : 16*√(k*t) ≤ ε*s
  small : 16*(U^(k+1)*ENNReal.ofReal ε) ≤ 1

theorem Plan.local_bound (h : Plan hv hL ht s ε k u H U B M)
    (hW : Measurable W) (hw : ∀ x, 1 ≤ W x) (hu : ∀ x, W x ≤ U)
    (n : ℕ) (hV : ∀ j ≤ n+1, total v L t W j ≤ V) (o : Space) :
    loadAt hv hL ht W s n o ≤ M*V := by
  induction n using Nat.strong_induction_on generalizing o with
  | ind n ih =>
    by_cases hn : n < k
    · exact (at_start hv hL ht hW s n o).trans
        (mul_le_mul' ((Nat.cast_le.mpr (show n+1 ≤ k by omega)).trans h.fit)
          (hV _ le_rfl))
    have hprev : ∀ j < n, AtMost v L t s W j (M*V) := fun j hj =>
      atMost_of_load hv hL ht hW hw (ih j hj (fun i hi => hV i (by omega)))
    have ha := away_sum hv hL ht hW h.height hu h.fin h.radius o
      (le_of_not_gt hn) h.width hprev
    have he := integrated hv hL ht h.rule h.gap h.short hW o n
    refine absorb rfl h.gain h.limit h.capacity h.budget h.strong h.small (he.trans ?_)
    refine add_le_add (mul_le_mul_right (hV _ le_rfl) _) (add_le_add
      (mul_le_mul_right ?_ _) (mul_le_mul_right ha _))
    obtain ⟨m,hm⟩ : ∃ m, n = m+k := ⟨n-k,by omega⟩
    have hh := cost_base hv hL ht hW h.height hu h.radius o h.steps B
      (hprev m (by have := h.steps; omega)) h.fin (fun j _ hj => hV j (by omega))
    rw [← hm] at hh
    exact hh.trans_eq (by rw [mul_assoc (ENNReal.ofReal _)])

end Bulk.Current
