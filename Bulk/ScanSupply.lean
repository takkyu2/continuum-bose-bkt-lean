module

public import Bulk.ScanStrong
public import Bulk.Reserve

/-! # Counting the legs that survive all four exceptional sets -/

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

def limit (c C : ℝ) := 27818127*C+c

set_option maxHeartbeats 650000 in
lemma supply (hv : IsRepulsive v) (hr : ∀ y, 1 < ‖y‖ → v y = 0)
    (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16) (m : ℕ)
    (hd : d ≤ L / k / 4) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hD : 6 * (L / k) < D)
    (hz : 0 < ζ) (hzs : ζ ≤ L / k) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((univ.filter fun i => boxOf L k (Q i 0) = y).card : ℝ) ≤ C)
    (harea : 140608 * C * ζ ^ 3 ≤ ν/2 * (L / k) ^ 3)
    (hcount' : ∀ y ∈ boxNear 200 {x}, ((univ.filter fun i => boxOf L k (P i 0) = y).card : ℝ) ≤ C)
    (hA : 27818127 * C + ε ≤ A)
    (hlong : ((Finset.univ.filter fun i => IsLong d (withEnd (P i) (Q i 0)) ∧
      Visits L 150 x (withEnd (P i) (Q i 0))).card : ℝ) ≤ ε)
    (hlong' : ((Finset.univ.filter fun i => IsLong d (withEnd (Q i) (b i)) ∧
      Visits L 150 x (withEnd (Q i) (b i))).card : ℝ) ≤ ε)
    (hP : ((failed (account (charge hv L hh m j) ζ D ν) A
      (extend P (fun l => Q l 0)) x).card : ℝ) ≤ ε)
    (hQ : ((failed (account (charge hv L hh m j) ζ D ν) A (extend Q b) x).card : ℝ) ≤ ε) :
    ((Finset.univ.filter fun i => boxOf L k (P i 0) = x).card : ℝ) - 4 * ε ≤
      (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧ IsStrong v L h m (L/k) ζ ν P Q b i).card := by
  have hs : d < L / k := by linarith
  have hx : x ∈ boxNear 0 {x} := self_mem_boxNear 0 x
  have hV := (card_visitors_le hL P (fun l => Q l 0) x hs hC hcount' hlong).trans hA
  have hU := (card_visitors_le hL Q b x hs hC hcount hlong').trans hA
  set S₀ := Finset.univ.filter fun i => boxOf L k (P i 0) = x
  set S := Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧ IsStrong v L h m (L/k) ζ ν P Q b i
  set S₁ := Finset.univ.filter fun i => IsLong d (withEnd (P i) (Q i 0)) ∧
      Visits L 150 x (withEnd (P i) (Q i 0)) with hs₁
  set S₂ := Finset.univ.filter fun i => IsLong d (withEnd (Q i) (b i)) ∧
      Visits L 150 x (withEnd (Q i) (b i)) with hs₂
  set S₃ := failed (account (charge hv L hh m j) ζ D ν) A (extend P (fun l => Q l 0)) x
  set S₄ := failed (account (charge hv L hh m j) ζ D ν) A (extend Q b) x
  have h1 : S₀ ⊆ S ∪ (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄))) := by
    intro i hi
    simp only [S₀, S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hi ⊢
    have h150 : ∀ (r' : ℕ), r' ≤ 150 → ∀ y : Fin 3 → ZMod k, y ∈ boxNear r' {x} → y ∈ boxNear 150 {x} :=
      fun r' hr' y hy => Removal.boxNear_mono hr' _ hy
    by_cases l1 : IsLong d (withEnd (P i) (Q i 0))
    · refine Or.inr (Or.inl ⟨l1, 0, ?_⟩)
      rw [withEnd_zero, hi]
      exact self_mem_boxNear 150 x
    have m1 : ‖Q i 0 - P i 0‖ ≤ d := by
      have := norm_le_of_not_isLong l1 (Fin.last _) 0
      rwa [withEnd_last, withEnd_zero] at this
    have m2 : boxOf L k (Q i 0) ∈ boxNear 1 {x} := by
      have := mem_boxNear_of_norm hL (r := 0) (r' := 1) (y := Q i 0) (y' := P i 0) (x := x)
        (by rw [hi]; exact hx) (((torusNorm_le_norm L _).trans m1).trans_lt (by push_cast; linarith))
      simpa using this
    by_cases l2 : IsLong d (withEnd (Q i) (b i))
    · refine Or.inr (Or.inr (Or.inl ⟨l2, 0, ?_⟩))
      rw [withEnd_zero]
      exact h150 1 (by norm_num) _ m2
    have m3 : ‖b i - Q i 0‖ ≤ d := by
      have := norm_le_of_not_isLong l2 (Fin.last _) 0
      rwa [withEnd_last, withEnd_zero] at this
    by_cases h3 : i ∈ S₃
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : i ∈ S₄
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    obtain ⟨hp,hp₁,hp₂⟩ := pay (P:=P) (b:=fun l => Q l 0) (x:=x) (f:=charge hv L hh m j)
      (ν:=ν) (D:=D) hL hzs (i:=i) (by rw [hi];exact self_mem_boxNear 1 x)
      (m1.trans hs.le) hV h3
    obtain ⟨hq,_,hq₂⟩ := pay (P:=Q) (b:=b) (x:=x) (f:=charge hv L hh m j)
      (ν:=ν) (D:=D) hL hzs (i:=i) m2 (m3.trans hs.le) hU h4
    exact Or.inl ⟨hi,strong (P:=P) (Q:=Q) (b:=b) (x:=x) (i:=i) (d:=d) (D:=D) hv hr hL hh hs1 hδ m ⟨hi,l1,l2,hp₁,hp₂,hq₂⟩ hd hν hν1 hp hq hD
      hz hzs hC hcount harea⟩
  have h2 : (S₀.card : ℝ) ≤ S.card + (S₁.card + (S₂.card + (S₃.card + S₄.card))) := by
    have h3 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h4 := Finset.card_union_le S₁ (S₂ ∪ (S₃ ∪ S₄))
    have h5 := Finset.card_union_le S₂ (S₃ ∪ S₄)
    have h6 := Finset.card_union_le S₃ S₄
    have h7 : S₀.card ≤ S.card + (S₁.card + (S₂.card + (S₃.card + S₄.card))) := by omega
    exact_mod_cast h7
  linarith

end Bulk.Scan
