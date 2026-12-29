module

public import Bulk.Bridge
import BoseGas2D.Gas.LoopGasSplit

/-! # The exact two time separations around the inserted cycle -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.LoopBounds
namespace Bulk.Arc
open Bulk.LoopBounds
variable {v : Space → ℝ≥0∞}

theorem distances (hv : IsRepulsive v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    {j k : ℕ} (ht : j*h+h = 1) (a b : Fin k) (hab : a < b) (i : Fin (j+1)) :
    (∫⁻ w, links (blockKernel (hop L h)) (finRotate k) w *
        pairValue v L (w b i - w a i) ∂(Measure.pi fun _ => cellLegs L j)) ≤
      ENNReal.ofReal (L^3) * (pheat L ((b.val - a.val : ℕ) : ℝ) 0 *
        pheat L ((k-(b.val - a.val) : ℕ) : ℝ) 0 * ENNReal.ofReal (strength v)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_ne_zero (show k ≠ 0 by omega) (Nat.succ_ne_zero j))
  let u : Fin (n+1) := Fin.cast hn (finProdFinEquiv (a,i))
  let z : Fin (n+1) := Fin.cast hn (finProdFinEquiv (b,i))
  have hu : u.val = i.val + (j+1)*a.val := rfl
  have hz : z.val = i.val + (j+1)*b.val := rfl
  have hd : u.val + (j+1) ≤ z.val := by
    rw [hu,hz,add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
  have hr : z.val + (j+1) ≤ u.val + (n+1) := by
    change k * (j+1) = n+1 at hn
    rw [hu,hz,← hn,add_assoc,add_assoc,← Nat.mul_succ, Nat.mul_comm k]
    have hb := Nat.mul_le_mul_left (j+1) b.isLt
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show z.val - u.val ≠ 0 by omega)
  have hmn : m < n := by omega
  have he : (⟨m+1,by omega⟩ : Fin (n+1)) + u = z := by
    apply Fin.ext
    rw [Fin.val_add,Nat.mod_eq_of_lt (by simp only [Fin.val_mk]; omega)]
    simp only [Fin.val_mk]
    omega
  have rot := lintegral_links_rotate (ν := volume.restrict (cell L)) (hop L h) u
    (fun w => pairValue v L (w ⟨m+1,by omega⟩ - w 0))
  simp only [he,zero_add] at rot
  unfold cellLegs
  rw [lintegral_links_blocks (hop L h) hn.symm (fun w => pairValue v L (w b i - w a i))]
  refine rot.trans_le ?_
  rw [bridge_mark hL hh hmn (fun x y => pairValue v L (y-x))
    ((measurable_pairValue hv.measurable L).comp (by fun_prop))]
  have hfirst : m + 1 = (b.val-a.val)*(j+1) := by
    change z.val - u.val = m+1 at hm
    rw [← hm,hu,hz,Nat.add_sub_add_left,Nat.sub_mul,Nat.mul_comm b.val,Nat.mul_comm a.val]
  have hsecond : n-(m+1)+1 = (k-(b.val-a.val))*(j+1) := by
    rw [Nat.sub_mul,hn,← hfirst]
    omega
  have eq (r d : ℕ) (he : r+1 = d*(j+1)) : r*h+h = (d:ℝ) := by
    rw [← add_one_mul,← Nat.cast_one (R:=ℝ),← Nat.cast_add,he,Nat.cast_mul,mul_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,ht,mul_one]
  let P := pheat L ((b.val - a.val : ℕ) : ℝ) 0
  let Q := pheat L ((k-(b.val - a.val) : ℕ) : ℝ) 0
  suffices (∫⁻ x in cell L, ∫⁻ y in cell L, hop L (m*h+h) x y *
        (pairValue v L (y-x) * hop L (((n-(m+1):ℕ):ℝ)*h+h) y x)) ≤
        ∫⁻ _x in cell L, P * Q * ENNReal.ofReal (strength v) by
    rw [setLIntegral_const,volume_cell hL,mul_comm _ (ENNReal.ofReal (L ^ 3))] at this
    exact this
  refine lintegral_mono fun x => ?_
  rw [← pair_integral hv hL x, ← lintegral_const_mul _ (show Measurable fun y => pairValue v L (y-x) from
    ((measurable_pairValue hv.measurable L).comp (by fun_prop)))]
  refine lintegral_mono fun y => ?_
  have hp : hop L (m*h+h) x y ≤ P := by
    refine (hop_le hL (by positivity) x y).trans_eq ?_
    rw [eq _ _ hfirst]
  have hq : hop L (((n-(m+1):ℕ):ℝ)*h+h) y x ≤ Q := by
    refine (hop_le hL (by positivity) y x).trans_eq ?_
    rw [eq _ _ hsecond]
  exact (mul_le_mul' hp (mul_le_mul_right hq _)).trans_eq (by ring)

end Bulk.Arc
