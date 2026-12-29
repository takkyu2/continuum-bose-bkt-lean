module

public import Bulk.EmpiricalGrid
public import Bulk.FugacityReturn

/-! # Marked return inequality for the continuum probability law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D x z a b c ε : ℝ} {n m j k i : ℕ}

def avg (v : Space → ℝ≥0∞) (L : ℝ) (N k : ℕ) (f : ℝ → ℝ) :=
  boseMean v L 1 N (fun π _ => f (count k π))

lemma mono (hv : IsRepulsive v) (hL : 0 < L) {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t ≤ g t) :
    avg v L n k f ≤ avg v L n k g := Tag.mono hv hL one_pos fun π => h _ (count_nn _ π)

lemma const (hv : IsRepulsive v) (hL : 0 < L) (n k : ℕ) (c : ℝ) :
    avg v L n k (fun _ => c) = c := mean_const hv hL one_pos n c

lemma scale (v : Space → ℝ≥0∞) (L : ℝ) (n k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    avg v L n k (fun t => c * f t) = c * avg v L n k f :=
  Tag.scale v L 1 c _

lemma raw (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hi : i ≤ n) (hn : ((n-i:ℕ):ℝ) ≤ D*L^3)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    L^3 * corrected D (strength v) (i+1) *
        (partZ v L (n-i) / partZ v L (n+1)) *
          avg v L (n-i) (i+1) (fun t => f (((i+1:ℕ):ℝ)+t)) ≤
        avg v L (n+1) (i+1) (fun t => t*f t) ∧
    avg v L (n+1) (i+1) (fun t => t*f t) ≤
      L^3 * torus L (i+1) * (partZ v L (n-i) / partZ v L (n+1)) *
        avg v L (n-i) (i+1) (fun t => f (((i+1:ℕ):ℝ)+t)) := by
  have hl := one_pos.trans_le hL
  have h₁ := partZ_pos hv hl (n+1)
  have h₂ := partZ_pos hv hl (n-i)
  have hF : ∀ π : Perm (Fin (n+1)), 0 ≤ pay (i+1) f π :=
    fun π => mul_nonneg (count_nn _ π) (hf _)
  have hG : ∀ σ : Perm (Fin (n-i)), 0 ≤ nextPay (i+1) f σ := fun _ => hf _
  have h := grid hv hL hD hi hn hf
  have ht : 0 ≤ torus L (i+1) := ENNReal.toReal_nonneg
  have hc := corrected_pos (D:=D) (I:=strength v) (Nat.succ_pos i)
  have lo := law_transfer hv hl one_pos hG hF
    (a:=L^3*corrected D (strength v) (i+1)) (by positivity) zero_le_one (fun m j => by
      rw [ENNReal.ofReal_one,one_mul]; exact (h m j).1)
  have up := law_transfer hv hl one_pos hF hG zero_le_one (b:=L^3*torus L (i+1)) (by positivity)
    (fun m j => by rw [ENNReal.ofReal_one,one_mul]; exact (h m j).2)
  rw [one_mul] at lo up
  unfold partZ at *
  unfold avg
  rw [mean_eq,mean_eq]
  unfold pay nextPay at lo up
  constructor <;> field_simp <;> linarith

end Bulk.Empirical
