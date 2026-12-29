module

public import Bulk.ShiftWeight
public import Bulk.ShiftCode

/-! # From a near codeword to any target in the admissible window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open Finset Classical
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}
variable {m n k j : ℕ}

lemma hit_one {i : ℕ} {v w : ℤ} (hi : i ∈ window m) (hv : |(v:ℝ)| ≤ D) (hw : |(w:ℝ)| ≤ H)
    {U : ℝ} (hU : Real.sqrt m + D + H ≤ U) (h : 2*U ≤ m) :
    ∃ k : ℕ, |(k:ℝ)-m| ≤ U ∧ (k:ℝ) = i + (w:ℝ) - v := by
  have ha := abs_le.mp (near_window hi)
  have hb := abs_le.mp hv
  have hc := abs_le.mp hw
  have hn : (0:ℝ) ≤ i + (w:ℝ) - v := by linarith
  have hn' : (0:ℤ) ≤ i + w - v := by exact_mod_cast hn
  have e : (((i:ℤ)+w-v).toNat : ℝ) = i + (w:ℝ) - v := by
    exact_mod_cast Int.toNat_of_nonneg hn'
  exact ⟨_,by rw [e];exact abs_le.mpr ⟨by linarith,by linarith⟩,e⟩

lemma price_floor (hm : 4 ≤ m) {U : ℝ} (hU : Real.sqrt m + D + H ≤ U) (h : 2*U ≤ m)
    (hw : inside H w) (hJ : 0 ≤ J) (hc : alpha^3 ≤ localMass m U ^ 3 * J)
    (z : Space) (t : ℝ) :
    alpha^3 ≤ box (2*m) (fun i j k => price z w D J (atIndex z t i j k)) := by
  have hp (i j k : ℕ) := price_nn (z:=z) (w:=w) (D:=D) hJ (atIndex z t i j k)
  by_cases he : ∃ i ∈ window m, ∃ j ∈ window m, ∃ k ∈ window m, atIndex z t i j k ∈ near z D
  · obtain ⟨i,hi,j,hj,k,hk,v,hv,he⟩ := he
    obtain ⟨a,ha,h₀⟩ := hit_one hi (hv 0) (hw 0) hU h
    obtain ⟨b,hb,h₁⟩ := hit_one hj (hv 1) (hw 1) hU h
    obtain ⟨c,hc',h₂⟩ := hit_one hk (hv 2) (hw 2) hU h
    refine hc.trans (target_floor hp (by omega) h ha hb hc' hJ ?_)
    have e : atIndex z t a b c = code z w := by
      unfold atIndex
      rw [h₀,h₁,h₂]
      simp [code,Fin.sum_univ_succ,atIndex] at he ⊢
      linarith only [he]
    rw [price,if_pos e]
    split <;> linarith
  · push Not at he
    refine window_floor hm hp ?_
    intro i hi j hj k hk
    rw [price,if_neg (he i hi j hj k hk)]
    split <;> linarith

end Bulk.RelayShift
