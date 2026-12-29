module

public import Bulk.DockLoss

/-! # A uniform choice of the loss rate and the packing tolerance -/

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

def speed (I c u x : ℝ) := min (c*u/2) (x*I/16)

lemma estimate (hv : IsRepulsive v) (hi : 0 < strength v) (hd : 0 < d) (hL : 0 < L)
    (hT : 0 < T) (hA : 0 < A) (hr : R₀ ≤ A/√d) (hs : s ≤ A)
    (hb : b ≤ 2*(2*(A/√d))) (hx : 0 < x) (hx' : 3*x ≤ u)
    (h : Separated L (2*(A/√d)) O)
    (hc : 6 ≤ speed (strength v) c u x * Pier.size m d T)
    (hp : Reed.moment v L T (d*strength v/T/2) (shortage L (2*(A/√d)) b O) n ≤
      fac (d*strength v/T/2*(x/(2*(2*A)^3)*(m*(d*(2*(A/√d))^3))))*Surf.Z v L T n)
    (hl : Tide.trace hv hL hT (miss (n:=n) L R₀ b (target m u d) O k) ≤
      fac (-(c*(d/T)*target m u d))*Surf.Z v L T n)
    (he : Tide.trace hv hL hT (many (n:=n) k (Far L (A/√d) (s/√d) O) (x*(m/√d))) ≤
      5*(fac (-(x*strength v/8*Pier.size m d T))*Surf.Z v L T n)) :
    Tide.trace hv hL hT (lost (n:=n) L (A/√d) b (s/√d) (x*(m/√d)) O k) ≤
      fac (-(speed (strength v) c u x * Pier.size m d T))*Surf.Z v L T n := by
  have hh := mul_le_mul_of_nonneg_right hx' (show 0 ≤ m/√d by positivity)
  have hh' : 3*(x*(m/√d)) ≤ target m u d := by
    rw [← mul_assoc];exact hh.trans_eq (by unfold target;ring)
  have ht : x/(2*(2*A)^3)*(m*(d*(2*(A/√d))^3)) = x*(m/√d)/2 := by
    rw [show 2*(A/√d)=(2*A)/√d by ring,Marsh.cubed hd]
    field_simp
  rw [ht] at hp
  have hn : 0 ≤ Pier.size m d T := by unfold Pier.size;positivity
  have h₁ := mul_le_mul_of_nonneg_right (show speed (strength v) c u x ≤ c*u/2 from min_le_left _ _) hn
  have h₂ := mul_le_mul_of_nonneg_right (show speed (strength v) c u x ≤ x*strength v/16
    from min_le_right _ _) hn
  refine total hv hL hT h (by positivity) hr (div_le_div_of_nonneg_right hs (by positivity))
    hb hh' (by positivity) hp hl he hc ?_ ?_ ?_
  · have he' : 0 ≤ x*strength v*Pier.size m d T := by positivity
    unfold Pier.size at *
    simp only [div_eq_mul_inv] at *
    linarith
  · unfold Pier.size target at *
    simp only [div_eq_mul_inv] at *
    linarith
  linarith

end Bulk.Dock
