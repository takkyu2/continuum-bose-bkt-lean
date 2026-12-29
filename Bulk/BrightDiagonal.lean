module

public import Bulk.BrightPay
public import Bulk.HalfClass
public import Bulk.TurnLimit

/-! # Removing self-pairs, then normalizing by ordered samples without replacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


open BoseGas2D.Gas (orbit)

lemma same_eq (hn : 0 < n) (π : Perm (Fin (n+1))) :
    same π = ((n+1:ℕ):ℝ)*n*Half.fraction π + ((n+1:ℕ):ℝ) := by
  have e : (((n+1:ℕ):ℝ)*n) ≠ 0 := by positivity
  rw [Half.fraction,mul_div_cancel₀ _ e]
  have h1 (i : Fin (n+1)) :
      (((orbit π i).card - 1 : ℕ):ℝ) = ((orbit π i).card:ℝ)-1 := by
    rw [Nat.cast_sub (BoseGas2D.Gas.Tag.size π i).1,Nat.cast_one]
  simp only [same,Table.collisions,count_univ,h1,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,sub_add_cancel]

lemma same_mean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n) :
    boseMean v L T (n+1) (fun π _ => same π) =
      ((n+1:ℕ):ℝ)*n*pairProbability v L T n + ((n+1:ℕ):ℝ) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  change _ = N*n*boseMean v L T (n+1) (fun π _ => Half.fraction π) + N
  conv_rhs => rhs;rw [← Tag.mean_const hv hL hT (n+1) N]
  rw [Tag.mean_eq,Tag.mean_eq,Tag.mean_eq]
  simp only [Tag.mass,same_eq hn,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  unfold N
  ring

lemma pairs (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hd : δ ≤ 1/100) (hm : 1 ≤ δ*((n+1:ℕ):ℝ))
    (h : target δ (n+1) ≤ boseMean v L T (n+1) (fun π _ => same π)) :
    1/2-12*δ ≤ pairProbability v L T n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he] at hm
    norm_num at hm
    linarith
  rw [same_mean hv hL hT hn] at h
  unfold target at h
  have hd' : 0 ≤ 1/2-12*δ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (n+1) (α:=ℝ))
  have h2 := mul_nonneg hd' (Nat.cast_nonneg (n+1) (α:=ℝ))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+1:ℕ):ℝ)*n)
  push_cast at *
  linarith only [h,h1,h2]

end Bulk.Bright
