module

public import Bulk.FirthMobile

/-! # The initial occupation and inward crossings pay for all visits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}


def initial (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :=
  (∑ i, zone L R O (P i)) - Shore.total q (zone L R O) π P

lemma initial_meas (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) :
    Measurable (initial L R O q π) :=
  (measurable_fun_sum _ fun i _ => (Dune.wells_meas ..).comp
    (measurable_pi_apply i)).sub (Shore.total_meas (Dune.wells_meas ..) _ _)

def row (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (P : Vec Space n)
    (i : Fin n) := if q < (orbit π i).card then zone L R O (P i) else 0

lemma initial_eq (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :
    initial L R O q π P = ∑ i, row L R O q π P (π i) := by
  rw [Equiv.sum_comp π (row L R O q π P),initial,Shore.total,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt (orbit π i).card q with h|h
  · simp [row,Shore.score,h,not_lt.mpr h]
  simp [row,Shore.score,h,not_le.mpr h]

def here (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (Y : Paths n j)
    (u : Fin (j+1)) (i : Fin n) :=
  if q < (orbit π i).card then region L R O (Y i u) else 0

lemma here_sum (L R : ℝ) (O : Fin m → Space) (q : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :
    Swale.tally q (visits L R O) π Y * (j+1:ℕ) = ∑ u, ∑ i, here L R O q π Y u i := by
  rw [Swale.tally,sum_mul,sum_comm (f:=fun u i => here L R O q π Y u i)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : q < (orbit π i).card
  · simp only [Swale.score,here,ite_eq_left hi,Cape.mean,div_mul_cancel₀ _ (by positivity :
      ((j+1:ℕ):ℝ) ≠ 0)]
  simp [Swale.score,here,hi]

lemma once (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q) (π : Perm (Fin n)) (Y : Paths n j)
    (i : Fin n) (u : Fin (j+1)) :
    here L R O q π Y u i ≤ row L R O q π (Harbor.head Y) (π i) +
      Wire.mark (i ∈ mobile L R R O 0 π (roll π Y u.val)) := by
  have hs : orbit π (π i) = orbit π i := by simpa [Sail.path] using Strait.same π i 1
  rw [here,row,hs]
  have hw := Wire.mark_nn (i ∈ mobile L R R O 0 π (roll π Y u.val))
  by_cases hh : q < (orbit π i).card
  · rw [ite_eq_left hh,ite_eq_left hh]
    have ht := Dune.wells_nn L (2*R) O (Harbor.head Y (π i))
    by_cases hx : ∃ p, Inside L R (O p) (Y i u)
    · obtain ⟨p,hp⟩ := hx
      refine (Cape.region_le hO hR _).trans ?_
      by_cases hy : Inside L (2*R) (O p) (Y (π i) 0)
      · rw [Tide.zone_one hO hR (p:=Harbor.head Y (π i)) hy];exact le_add_of_nonneg_right hw
      rw [Wire.mark_true (escape hR π Y i u (hq.trans_lt hh) hp hy)]
      exact le_add_of_nonneg_left ht
    have he : region L R O (Y i u) = 0 :=
      sum_eq_zero fun p _ => ite_eq_right (fun hp => hx ⟨p,hp⟩)
    rw [he];exact add_nonneg ht hw
  simp [hh,hw]

lemma phase (hO : Separated L R O) (hR : 0 < R) (hq : 1 ≤ q) (π : Perm (Fin n)) (Y : Paths n j)
    (u : Fin (j+1)) :
    ∑ i, here L R O q π Y u i ≤ initial L R O q π (Harbor.head Y) +
      ((mobile L R R O 0 π (roll π Y u.val)).card:ℝ) := by
  refine (sum_le_sum fun i _ => once hO hR hq π Y i u).trans_eq ?_
  rw [sum_add_distrib,initial_eq]
  unfold Wire.mark
  congr 1
  erw [← sum_filter];simp

end Bulk.Firth
