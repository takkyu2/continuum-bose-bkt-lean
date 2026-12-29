module

public import Bulk.EmpiricalLimit
public import Bulk.FugacityProfile

/-! # Uniform comparison of the marked law with its shift -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

def compareAt (v : Space → ℝ≥0∞) (L : ℝ) (N k : ℕ) (a b : ℝ) :=
  ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) →
    a * avg v L (N-k) k (fun t => f (k+t)) ≤ avg v L N k (fun t => t*f t) ∧
    avg v L N k (fun t => t*f t) ≤ b * avg v L (N-k) k (fun t => f (k+t))

lemma nn (hv : IsRepulsive v) (hL : 0 < L) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ avg v L n k f :=
  (const hv hL n k 0).ge.trans (mono hv hL fun t _ => hf t)

lemma compare_near (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (i : ℕ) (hη : 0 < η) :
    let y := vacuum (i+1) * z^(i+1)
    ∀ᶠ p in near x, compareAt p.v p.L (p.n+1) (i+1) ((y-η)*p.L^3) ((y+η)*p.L^3) := by
  let D := x+1
  let y := vacuum (i+1) * z^(i+1)
  have hD : 0 < D := by unfold D; positivity
  have hc : Continuous (fun I => corrected D I (i+1)) := by unfold corrected; fun_prop
  have hlow : Tendsto (fun p => corrected D (strength p.v) (i+1)) (near x)
      (𝓝 (vacuum (i+1))) := by
    simpa [Function.comp_def, corrected] using ((hc.tendsto 0).comp (weak (x:=x)))
  have hhigh := (torus_lim (Nat.succ_pos i)).comp (period_lim (x:=x))
  have ht := segment_lim hx hz h1 he i
  dsimp only
  filter_upwards [legal,many hx i,dense.eventually_le_const (by dsimp [D]; linarith : x < D),
    (hlow.mul ht).eventually_const_le (sub_lt_self y hη),
    (hhigh.mul ht).eventually_le_const (lt_add_of_pos_right y hη)]
    with p hp hi hd hl hu
  have hL := one_pos.trans_le hp.2
  have hv := pow_pos hL 3
  have hn : ((p.n-i:ℕ):ℝ) ≤ D*p.L^3 := (Nat.cast_le.mpr
    (by omega : p.n-i ≤ p.n+1)).trans ((div_le_iff₀ hv).mp hd)
  intro f hf
  have hc' := nn (n:=p.n-i) (k:=i+1) hp.1 hL (f:=fun t => f (((i+1:ℕ):ℝ)+t))
    (fun _ => hf _)
  have h := raw hp.1 hp.2 hD hi hn hf
  rw [Nat.add_sub_add_right]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hc') h.1
    rw [mul_comm (p.L^3) _,mul_right_comm _ (p.L^3)]
    exact mul_le_mul_of_nonneg_right hl hv.le
  · refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hc')
    rw [mul_comm (p.L^3) _,mul_right_comm _ (p.L^3)]
    exact mul_le_mul_of_nonneg_right hu hv.le

lemma around (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (i : ℕ) (hη : 0 < η) :
    let y := vacuum (i+1) * z^(i+1)
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p in near x, ∀ M : ℕ, 1 ≤ M →
      |(M:ℝ) - ((p.n+1:ℕ):ℝ)| ≤ d * p.L^3 →
      compareAt p.v p.L M (i+1) ((y-η)*p.L^3) ((y+η)*p.L^3) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := uniform_iff.mp (compare_near hx hz h1 he i hη)
  refine ⟨δ/2,half_pos hδ,uniform_iff.mpr ⟨δ/2,K,half_pos hδ,hK,?_⟩⟩
  intro p hv hl hi hd M hm ht
  have hp := one_pos.trans_le (hK.trans hl)
  obtain _ | m := M
  · omega
  refine h ⟨p.v,p.L,m⟩ hv hl (hi.trans (half_lt_self hδ).le) ?_
  unfold Trial.density at *
  dsimp only
  have hm := (div_le_iff₀ (pow_pos hp 3)).mpr ht
  rw [← abs_of_pos (pow_pos hp 3),← abs_div,sub_div] at hm
  exact (abs_sub_le _ (((p.n+1:ℕ):ℝ)/p.L^3) _).trans ((add_le_add hm hd).trans_eq
    (add_halves _))

end Bulk.Empirical
