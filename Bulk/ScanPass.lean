module

public import Bulk.ScanAccount
public import Bulk.ScanLive
public import Bulk.ReserveCount

/-! # Passing a short arm after testing only its visitors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric
open Reserve Choice CountBound
variable {ζ D ν d : ℝ} {x : Box k} {i : Fin n}
  {P Q : Fin n → Arm j} {b : Fin n → Space}

def extend (c : Fin n → Arm j) (f : Fin n → Space) : Fin n → Arm (j+1) :=
  fun l => withEnd (c l) (f l)

def bill (g : Fee L r) (W : Fin n → Arm r) (x : Box k) (i : Fin n) (a z : Space) :=
  sumCost g W (observers L x W (univ.erase i)) a z

lemma pass (hv : IsRepulsive v) (hr : ∀ y, 1 < ‖y‖ → v y = 0)
    (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16)
    (m : ℕ) (c : Fin n → Arm j) (f : Fin n → Space) (x : Box k)
    (i : Fin n) (a z : Space)
    (ha : ∃ p : Space, boxOf L k p = x ∧ ‖a - p‖ ≤ 6 * (L / k)) (haz : ‖z - a‖ ≤ 6 * (L / k))
    (hcost : bill (charge hv L hh m j) (extend c f) x i a z ≤ ENNReal.ofReal (1/4)) :
    ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤
      armKernel v L h m (L / k) (univ.erase i) c a z := by
  have hs : 0 < L / k := one_pos.trans_le hs1
  have he (l : Fin n) : init (extend c f l) = c l := funext fun i => withEnd_castSucc _ _ i
  simp only [bill,sumCost,charge,he] at hcost
  refine live hv hs hh hδ m _ _ c a z haz ?_ hr hcost
  · intro i' hi' hi'V w hwa hw hcontact
    refine hi'V ?_
    obtain ⟨p, hp, hap⟩ := ha
    obtain ⟨k', hk'⟩ := hcontact
    simp only [observers, Finset.mem_filter]
    refine ⟨hi', ?_⟩
    refine ⟨k'.castSucc, ?_⟩
    rw [extend,withEnd_castSucc]
    have h1 : torusNorm L (c i' k' - p) < (18 : ℕ) * (L / k) := by
      calc torusNorm L (c i' k' - p) = torusNorm L ((c i' k' - w k') + ((w k' - w 0) + (a - p))) := by
            rw [hwa]; congr 1; abel
        _ ≤ torusNorm L (c i' k' - w k') + ‖(w k' - w 0) + (a - p)‖ := torusNorm_triangle _ _ _
        _ ≤ L / k + (10 * (L / k) + 6 * (L / k)) := by
            rw [torusNorm_sub_comm]
            refine add_le_add (hk'.trans hs1) ((norm_add_le _ _).trans (add_le_add (hw k') hap))
        _ < _ := by push_cast; linarith
    have h2 := mem_boxNear_of_norm hL (r := 0) (x := x) (by rw [hp]; exact self_mem_boxNear 0 x) h1
    exact Removal.boxNear_mono (by norm_num) _ h2

lemma pay {f : Fee L (j+1)} (hL : 0 < L) (hζ : ζ ≤ L/k)
    (hx : boxOf L k (P i 0) ∈ boxNear 1 {x}) (hs : ‖b i-P i 0‖ ≤ L/k)
    (hA : ((univ.filter fun l => Visits L 150 x (withEnd (P l) (b l))).card : ℝ) ≤ A)
    (hf : i ∉ failed (account f ζ D ν) A (extend P b) x) :
    bill (account f ζ D ν) (extend P b) x i (P i 0) (b i) < 2 ∧
    (∀ l, l ≠ i → ζ < torusNorm L (P i 0 - P l 0)) ∧
    (∀ l, l ≠ i → ζ < torusNorm L (b i - b l)) := by
  have hk : 0 < L/k := div_pos hL (Nat.cast_pos.mpr (NeZero.pos k))
  have hp : bill (account f ζ D ν) (extend P b) x i (P i 0) (b i) < 2 := by
    by_contra! he
    apply hf
    simp only [failed,mem_filter,Finset.mem_univ,true_and,flagged,extend,withEnd_zero,withEnd_last]
    refine ⟨hx,hs,le_trans ?_ hA,he⟩
    apply Nat.cast_le.mpr
    exact Finset.card_le_card (fun l hl => mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hl).2⟩)
  refine ⟨hp,?_,?_⟩
  · intro l hl
    by_contra! h
    have hm : l ∈ observers L x (extend P b) (univ.erase i) := by
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hl,Finset.mem_univ _⟩,0,?_⟩
      rw [extend,withEnd_zero]
      refine Removal.boxNear_mono (by norm_num : 2+1 ≤ 150) _ (mem_boxNear_of_norm hL hx ?_)
      rw [torusNorm_sub_comm]
      push_cast
      linarith
    have hb := (check_guard hp hm).1
    rw [extend,withEnd_zero] at hb
    exact hb.not_ge h
  · intro l hl
    by_contra! h
    have hb := mem_boxNear_of_norm hL (r':=2) hx
      (((torusNorm_le_norm L _).trans hs).trans_lt (by push_cast; linarith))
    have hm : l ∈ observers L x (extend P b) (univ.erase i) := by
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hl,Finset.mem_univ _⟩,Fin.last _,?_⟩
      rw [extend,withEnd_last]
      refine Removal.boxNear_mono (by norm_num : 2+(2+1) ≤ 150) _ (mem_boxNear_of_norm hL hb ?_)
      rw [torusNorm_sub_comm]
      push_cast
      linarith
    have ht := (check_guard hp hm).2
    rw [extend,withEnd_last] at ht
    exact ht.not_ge h

end Bulk.Scan
