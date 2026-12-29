module

public import Bulk.BayField

/-! # Each occupied box supplies a probe on the cover -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}

lemma image_le (hv : IsRepulsive v) (hL : 0 < L) (P : Vec Space n)
    {i l : Fin n} (hi : l ≠ i) (a : Fin 3 → ℤ) :
    (v (P i - P l + period L a)).toReal ≤ field v L (cutoff hv hL) P i := by
  refine le_trans ?_ (single_le_sum (f:=link v L (cutoff hv hL) P i)
    (fun b _ => link_nonneg _ _ _ _ _ _) (mem_univ l))
  have he : pairValue v L (P i - P l) ≤ (cutoff hv hL : ℝ≥0∞) :=
    (has_height hv hL).choose_spec _
  rw [link,if_neg (Ne.symm hi),min_eq_left he]
  refine ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt he (by simp))) ?_
  rw [pairValue_eq hv.even]
  exact ENNReal.le_tsum (f:=fun u => v (P i - P l + period L u)) a

theorem access (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hk : 0 < k)
    (hs : L / k ≤ √t) (P : Vec Space n) :
    Access v t (fun y => field v L (cutoff hv hL) (put y P) 0)
      (fun y => flag L k 0 (put y P)) := by
  refine ⟨(flag_meas L k 0).comp (show Measurable (fun y => put y P) by fun_prop),
    fun y => flag_le _ _ _ _,fun y => field_nonneg _ _ _ _ _,?_⟩
  intro y hy
  obtain ⟨l,hl,he⟩ : Busy L k 0 (put y P) := by
    by_contra hn; simp [flag,hn] at hy
  obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl
  simp only [put_zero,put_succ] at he
  have hkl : (k:ℝ)*(L/k) = L := by field_simp
  have hb := Survive.near_of_boxOf hk (show 0 < L/k by positivity) (x:=y) (x':=P l)
    (by rwa [hkl])
  rw [hkl] at hb
  obtain ⟨a,ha⟩ := Choice.exists_norm_lt
    (show torusNorm L (y-P l) < 4*√t by linarith [Real.sqrt_pos.mpr ht])
  refine ⟨P l - period L a,by rw [show y-(P l - period L a) = y-P l + period L a by abel]; exact ha.le,?_⟩
  intro z
  have hm := image_le hv hL (put z P) (i:=0) (Fin.succ_ne_zero l) a
  rw [show z-(P l - period L a) = z-P l + period L a by abel]
  simpa only [put_zero,put_succ] using hm

end Bulk.Bay
