module

public import Gas.TubeBridge
public import Gas.BathFactor
import BoseGas2D.Gas.ChoiceTorus
import BoseGas2D.Gas.SurviveIsPiece

/-! # A packing bound controls all pair interactions inside the tubes -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Bath Disk LoopChain

variable {j k : ℕ} {ρ L h t B : ℝ}

def reach (t : ℝ) := 2*(radius t + 1)+1

def nearby (L R : ℝ) (C : Fin k → Plane) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun l => torusNorm L (C i - C l) ≤ R

def Packed (L t B : ℝ) (C : Fin k → Plane) : Prop :=
  ∀ i, ((nearby L (reach t) C i).card : ℝ) ≤ B

def Route (L t B : ℝ) (x y : Plane) (C : Fin (k+1) → Plane) : Prop :=
  C 0 = x ∧ (∀ i : Fin k, ‖C i.succ - C i.castSucc‖ ≤ 1) ∧
    ‖y - C (Fin.last k)‖ ≤ 1 ∧ Packed L t B C

def Fits (L : ℝ) (C X : Fin k → Plane) := ∀ i, torusNorm L (X i - C i) ≤ 1

lemma prox (L : ℝ) (u v w : Plane) :
    torusNorm L (u-w) ≤ torusNorm L (u-v) + torusNorm L (v-w) := by
  simpa only [sub_add_sub_cancel] using Survive.torusNorm_add_le L (u-v) (v-w)

lemma encounter {C X : Fin k → Plane} {v : Paths j k} (hf : Fits L C X)
    (h₀ : ∀ i, v i 0 = X i) (hc : ∀ i, Confined (radius t) (v i)) (i l : Fin k) (s : Fin (j+1))
    (h : torusNorm L (v i s-v l s) ≤ 1) :
    l ∈ nearby L (reach t) C i := by
  have ha (a : Fin k) : torusNorm L (v a s-C a) ≤ radius t + 1 := by
    refine (prox L _ (X a) _).trans (add_le_add ?_ (hf a))
    rw [← h₀ a]
    exact (Survive.torusNorm_le_norm _ _).trans (hc a s)
  have hi := prox L (C i) (v i s) (C l)
  rw [Choice.torusNorm_sub_comm L (C i) (v i s)] at hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold reach
  linarith [ha i,ha l,prox L (v i s) (v l s) (C l)]

theorem pair_bound (ρ : ℝ) (hh : 0 < h) (he : ((j:ℝ)+1)*h = t)
    {C X : Fin k → Plane} {v : Paths j k} (hp : Packed L t B C)
    (hf : Fits L C X) (h₀ : ∀ i, v i 0 = X i) (hc : ∀ i, Confined (radius t) (v i)) :
    pairSum (E ρ L h 1) v ≤ k * (B*t) := by
  have ht : 0 < t := he ▸ by positivity
  let N := nearby L (reach t) C
  have hu (i l : Fin k) : E ρ L h 1 (v i) (v l) ≤ if l ∈ N i then t else 0 := by
    split
    next =>
      rw [E,legEnergy]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun s _ => ?_)) hh.le).trans_eq ?_
      · have ha : min (disk ρ (torusNorm L (v i s-v l s))) ((1:ℕ):ℝ≥0∞) ≤ 1 :=
          by simpa using min_le_right (disk ρ (torusNorm L (v i s-v l s))) (1:ℝ≥0∞)
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ha
      · simp [mul_comm h, he]
    next hn =>
      have ha (s : Fin (j+1)) : disk ρ (torusNorm L (v i s-v l s)) = 0 :=
        range_disk _ _ (lt_of_not_ge fun h => hn (encounter hf h₀ hc i l s h))
      simp [E,legEnergy,ha]
  have hv (i : Fin k) : (∑ l, if i = l then (0:ℝ) else E ρ L h 1 (v i) (v l)) ≤ B*t := by
    refine (Finset.sum_le_sum (g := fun l => if l ∈ N i then t else 0) fun l _ => ?_).trans ?_
    · split
      · split <;> simp [ht.le]
      · exact hu i l
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hp i) ht.le
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hnn := pairSum_nonneg (legEnergy_nonneg (disk ρ) L hh.le 1) v
  unfold pairSum at hnn ⊢
  unfold E at *
  linarith

end BoseGas2D.Gas.Tube
