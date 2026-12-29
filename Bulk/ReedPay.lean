module

public import Bulk.ReedCheap

/-! # Returning a nonlinear tilt to the prescribed canonical ensemble -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reed
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C x y z M A R : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}
    {U V B K α β H : ℝ≥0∞}
variable {Y : Score} {psi : Space → ℝ}

def moment (v : Space → ℝ≥0∞) (L T a : ℝ) (Y : Score) (n : ℕ) :=
  mass v L (1/T) (shift 0 a Y n)

lemma moment_eq (v : Space → ℝ≥0∞) (L T x a : ℝ) (Y : Score) (n : ℕ) :
    mass v L (1/T) (shift x a Y n) = fac (n*x) * moment v L T a Y n := by
  unfold moment mass mean
  rw [mul_left_comm (fac _),← lintegral_const_mul' _ _ (fac_fin _)]
  refine congrArg _ (lintegral_congr fun P => ?_)
  rw [← mul_assoc,shift,shift,fac_mul,mul_zero,zero_add]

lemma refund (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (h : Fits Y f witness)
    (ha : 0 ≤ a) (hx : a ≤ x) (hA : 0 ≤ A)
    (hm : mean L (fun P => ENNReal.ofReal (Y n P) * pay v L (1/T) (shift x a Y n) P) ≤
      ENNReal.ofReal A * mass v L (1/T) (shift x a Y n)) :
    mass v L (1/T) (shift x a Y n) ≤ fac (a*A)*(fac (n*x)*Surf.Z v L T n) := by
  rw [← mul_assoc,fac_mul,← stop_branch hv hL hT n]
  have hw := pay_meas hv hL (one_div_pos.mpr hT) ((shift_reg h ha hx).meas n)
  have hj : Measurable (fun P : Vec Space n => fac (a*A+n*x)*symHeat v L (1/T) P P) :=
    (phys_meas hv hL (one_div_pos.mpr hT) measurable_id measurable_id).const_mul _
  refine profit ha (h.meas n) (fun P => h.nonneg P) hA hw hj ?_ (shift_fin hv hL hT h ha x n) hm
  intro P
  change fac (a*(A-Y n P)) * (fac (n*x + a*Y n P) * symHeat v L (1/T) P P) ≤ _
  rw [← mul_assoc,fac_mul,
    show a*(A-Y n P)+(n*x+a*Y n P)=a*A+n*x by ring]

theorem mgf (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Screen L (k*(1/T)) f g near witness B H) (hy : Fits Y f witness)
    (hψ : ∀ p, g p = ENNReal.ofReal (psi p)) (hp : ∀ p, 0 ≤ psi p) (hm : Measurable psi)
    (he : α*β = 1) (hα : α ≠ ∞) (ha : 0 < a) (hx : a ≤ x) (hM : 0 ≤ M)
    (hk : 0 < k) (hA : (k:ℝ) ≤ A) (hR : (∫⁻ q in cell L, f q) ≤ U)
    (hc : bill L (1/T) k (fac (x+a)) 1 U B H (ENNReal.ofReal (2*M)) α β ≤ ENNReal.ofReal A)
    (hj : ∀ j < n, Shore.den v L T j / Shore.den v L T (j+1) ≤ Real.exp x)
    (hz : ∀ j ≤ n, laplace v L T (2*a) psi j ≤ fac (2*a*M)*Surf.Z v L T j) :
    moment v L T a Y n ≤ fac (a*A)*Surf.Z v L T n := by
  obtain ⟨m,hm₀,hmax⟩ := Finset.exists_max_image (range (n+1))
    (fun j => mass v L (1/T) (shift x a Y j)) (nonempty_range_iff.mpr (by omega))
  have hmn := Nat.le_of_lt_succ (mem_range.mp hm₀)
  have hb (j) (hj' : j ≤ n) := hmax j (mem_range.mpr (by omega))
  have hs := score_bound (n:=m) hv hL hT h hy he hα ha hx hk hA hR hc
    (fun j hj' => hb _ (hj'.trans hmn)) (fun j hj' =>
      (average hv hL hT h hy hψ hp hm ha hx hM (hz _ (hj'.trans hmn))).trans
        (mul_le_mul_right (hb j (hj'.trans hmn)) _))
  have hh := (hb n le_rfl).trans (refund hv hL hT hy ha.le hx (le_trans (by positivity) hA) hs)
  have hp' := base_max hv hL hT hj (fun _ => 0) m hmn
  rw [base_eq hv hL hT] at hp'
  rw [moment_eq] at hh
  apply (ENNReal.mul_le_mul_iff_right (fac_pos (n*x)).ne' (fac_fin _)).mp
  rw [mul_left_comm (fac (n*x))]
  exact hh.trans (mul_le_mul_right hp' _)

end Bulk.Reed
