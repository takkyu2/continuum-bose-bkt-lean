module

public import Bulk.DockPay

/-! # Aggregating the three errors with one exponential rate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

lemma cost (hc : 6 ≤ c) (h : 2*c ≤ x) (h' : 2*c ≤ y) (h'' : 2*c ≤ u) :
    fac (-x) + (fac (-y) + 5*fac (-u)) ≤ fac (-c) := by
  have hz : 7 ≤ fac c := by
    have hh : (7:ℝ) ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
    simpa [fac] using ENNReal.ofReal_le_ofReal hh
  refine le_trans (add_le_add (fac_le.mpr (neg_le_neg h))
    (add_le_add (fac_le.mpr (neg_le_neg h')) (mul_le_mul_right (fac_le.mpr (neg_le_neg h'')) _))) ?_
  rw [show ∀ x : ℝ≥0∞, x+(x+5*x) = 7*x by intro x;ring]
  exact le_trans (mul_le_mul_left hz _) (by rw [fac_mul,show c + -(2*c) = -c by ring])

lemma total (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Separated L (2*R) O) (hR : 0 < R) (hr : R₀ ≤ R) (hs : s ≤ R)
    (hb : b ≤ 2*(2*R)) (hx : 3*x ≤ y) (ha : 0 ≤ α)
    (hp : Reed.moment v L T α (shortage L (2*R) b O) n ≤ fac (α*(x/2))*Surf.Z v L T n)
    (hl : Tide.trace hv hL hT (miss (n:=n) L R₀ b y O k) ≤ fac (-u)*Surf.Z v L T n)
    (he : Tide.trace hv hL hT (many (n:=n) k (Far L R s O) x) ≤ 5*(fac (-η)*Surf.Z v L T n))
    (hc : 6 ≤ c) (h₁ : 2*c ≤ α*(x/2)) (h₂ : 2*c ≤ u) (h₃ : 2*c ≤ η) :
    Tide.trace hv hL hT (lost (n:=n) L R b s x O k) ≤ fac (-c)*Surf.Z v L T n := by
  have hw : Measurable (shortage L (2*R) b O n) :=
    (pop_meas _ _ _ _).sub (Finset.measurable_sum _ (fun _ _ => rank_meas _ _ _ _ _))
  have hv' : Measurable (fun P : Vec Space n => fac (α * shortage L (2*R) b O n P)) := by
    unfold fac;fun_prop
  refine le_trans (Tide.pay hv hL hT hv' (prices h hR hr hs hb hx ha k)) ?_
  rw [plus hv hL hT (miss_meas _ _ _ _ _ _)]
  rw [moment_eq'] at hp
  refine le_trans (add_le_add (mul_le_mul_right hp _) (add_le_add hl he)) ?_
  rw [← mul_assoc,fac_mul,show -(α*x)+α*(x/2) = -(α*(x/2)) by ring,
    ← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_left (cost hc h₁ h₂ h₃) _

end Bulk.Dock
