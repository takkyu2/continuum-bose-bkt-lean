module

public import Bulk.BasinPrice

/-! # Multiplying a spatial weight by a constant fugacity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

def boost (x : ℝ) (W : Space → ℝ≥0∞) (p : Space) := fac x * W p

lemma boost_meas (x : ℝ) (hW : Measurable W) : Measurable (boost x W) := hW.const_mul _

lemma factors_boost (x : ℝ) (W : Space → ℝ≥0∞) (P : Vec Space n) :
    factors (boost x W) P = fac (n*x) * factors W P := by
  rw [factors,factors,fac,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
  simp only [boost,fac,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

lemma integral_boost (x : ℝ) (W : Space → ℝ≥0∞)
    (L : ℝ) (n : ℕ) (D : Vec Space n → ℝ≥0∞) :
    mean L (fun P => factors (boost x W) P * D P) =
      fac (n*x) * mean L (fun P => factors W P * D P) := by
  simp only [mean,factors_boost,mul_assoc,lintegral_const_mul' _ _ (fac_fin _)]
  rw [mul_left_comm]

lemma total_boost (x : ℝ) (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) :
    total v L t (boost x W) n = fac (n*x)*total v L t W n :=
  integral_boost x W L n (fun P => symHeat v L t P P)

lemma den_boost (x : ℝ) (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) (p q : Space) :
    den v L t (boost x W) n p q = fac (n*x)*den v L t W n p q :=
  integral_boost x W L n (fun P => symHeat v L t (put p P) (put q P))

lemma load_disk (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (R : ℝ) (n : ℕ) (o : Space) :
    loadAt hv hL ht W R n o =
      mean L (fun P : Vec Space (n+1) => probe (disk L R o) P * weight v L t W P) := by
  simp_rw [probe_disk hv hL ht]
  exact (inspected_eq hv hL ht hW R o 0 measurable_const n 0).symm

lemma load_boost (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (x R : ℝ) (n : ℕ) (o : Space) :
    loadAt hv hL ht (boost x W) R n o = fac ((n+1:ℕ)*x)*loadAt hv hL ht W R n o := by
  rw [load_disk hv hL ht (boost_meas x hW),load_disk hv hL ht hW]
  simp only [weight,factors_boost,mul_assoc,mul_left_comm (probe _ _) (fac _),mean,
    lintegral_const_mul' _ _ (fac_fin _)]
  rw [mul_left_comm]

end Bulk.Basin
