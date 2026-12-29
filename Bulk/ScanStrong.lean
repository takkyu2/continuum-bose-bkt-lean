module

public import Bulk.ScanPass
public import Bulk.ReserveStrong
public import Bulk.ScanLost

/-! # Two paid arms give a strongly good leg -/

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

lemma strong (hv : IsRepulsive v) (hr : ∀ y, 1 < ‖y‖ → v y = 0)
    (hL : 0 < L) (hh : 0 < h) (hs1 : 1 ≤ L / k)
    (hδ : (j + 1 : ℝ) * h ≤ (L / k) ^ 2 / 16) (m : ℕ)
    (hi : IsCandidate L ζ d P Q b x i) (hd : d ≤ L / k / 4)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hp : bill (account (charge hv L hh m j) ζ D ν)
      (extend P (fun l => Q l 0)) x i (P i 0) (Q i 0) < 2)
    (hq : bill (account (charge hv L hh m j) ζ D ν) (extend Q b) x i (Q i 0) (b i) < 2)
    (hD : 6 * (L / k) < D)
    (hz : 0 < ζ) (hzs : ζ ≤ L / k) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((univ.filter fun i => boxOf L k (Q i 0) = y).card : ℝ) ≤ C)
    (harea : 140608 * C * ζ ^ 3 ≤ ν/2 * (L / k) ^ 3) :
    IsStrong v L h m (L / k) ζ ν P Q b i := by
  have hs : 0 < L / k := one_pos.trans_le hs1
  have g1 := hi.last
  have g2 := hi.middle
  let f := charge hv L hh m j
  let W := extend P (fun l => Q l 0)
  let Y := extend Q b
  have hP := check_cost hp hν
  have hQ := check_cost hq hν
  have test (z : Space) (ha : ‖z - P i 0‖ ≤ 6 * (L / k)) (hb : ‖b i - z‖ ≤ 6 * (L / k))
      (hsep : ∀ i', i' ≠ i → ζ < torusNorm L (z - Q i' 0))
      (h1 : bill f W x i (P i 0) z ≤ ENNReal.ofReal (1/4))
      (h2 : bill f Y x i z (b i) ≤ ENNReal.ofReal (1/4)) :
      PassesTests v L h m (L / k) ζ P Q b (univ.erase i) i z := by
    refine ⟨ha,hb,fun l hl => hsep l (Finset.ne_of_mem_erase hl),?_,?_⟩
    · exact pass hv hr hL hh hs1 hδ m P (fun i => Q i 0) x i _ _
        ⟨P i 0,hi.box,by rw [sub_self,norm_zero]; linarith⟩ ha h1
    · exact pass hv hr hL hh hs1 hδ m Q b x i _ _ ⟨P i 0,hi.box,ha⟩ hb h2
  refine ⟨⟨fun k' => ?_, fun k' => ?_⟩, fun i' hi' => ⟨?_, ?_⟩, ?_, fun dd c => ?_⟩
  · linarith [hi.first k']
  · linarith [hi.second k']
  · exact hi.isolated_first i' hi'
  · exact hi.isolated_last i' hi'
  · have h1 : ENNReal.ofReal (ν/32) ≤ ENNReal.ofReal (1/4) := ENNReal.ofReal_le_ofReal (by linarith)
    exact test _ (by linarith) (by linarith) hi.isolated_middle (hP.1.trans h1) (hQ.1.trans h1)
  · let S := planeBox (L / k) (nextCell (L / k) (P i 0) dd c)
    let A := {z | z ∈ S ∧ ∃ i', i' ≠ i ∧ torusNorm L (z - Q i' 0) ≤ ζ}
    let B := {z | ‖z-P i 0‖ < D ∧ ¬ bill f W x i (P i 0) z ≤ ENNReal.ofReal (1/4)}
    let E := {z | ‖z-b i‖ < D ∧ ¬ bill f Y x i z (b i) ≤ ENNReal.ofReal (1/4)}
    have h1 : volume A ≤ ENNReal.ofReal (140608 * C * ζ ^ 3) :=
      volume_excluded_le hL hz hzs (fun i => Q i 0) hi.box hC hcount dd c
    have hB : volume B ≤ ENNReal.ofReal (ν/8) := lost_first hν.le hP.2.1
    have hE : volume E ≤ ENNReal.ofReal (ν/8) := lost_second hν.le hQ.2.2
    have h2 : volume (A ∪ B ∪ E) ≤ ENNReal.ofReal (ν * (L / k) ^ 3) := by
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add h1 hB)) hE).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add
        (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hs1 (n:=3)) hν.le]
    have h3 : ENNReal.ofReal ((1 - ν) * (L / k) ^ 3) ≤ volume (S \ (A ∪ B ∪ E)) := by
      rw [sub_mul, one_mul, ENNReal.ofReal_sub _ (by positivity),
        ← volume_planeBox hs (nextCell (L / k) (P i 0) dd c)]
      exact le_trans (tsub_le_tsub_left h2 _) le_measure_sdiff
    refine h3.trans (measure_mono ?_)
    rintro z ⟨hz, hz1⟩
    have h6 := norm_sub_le_of_mem_nextCell hs hz
    have h7 : ‖b i - z‖ ≤ 6 * (L / k) := by
      calc ‖b i - z‖ = ‖((b i - Q i 0) + (Q i 0 - P i 0)) - (z - P i 0)‖ := by congr 1; abel
        _ ≤ (‖b i - Q i 0‖ + ‖Q i 0 - P i 0‖) + ‖z - P i 0‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    refine ⟨hz,test z (by linarith) h7 (fun i' hi' => lt_of_not_ge fun he =>
      hz1 (Or.inl (Or.inl ⟨hz,i',hi',he⟩))) ?_ ?_⟩
    · exact Classical.byContradiction fun h => hz1 (Or.inl (Or.inr ⟨by linarith,h⟩))
    · exact Classical.byContradiction fun h => hz1 (Or.inr ⟨by rw [norm_sub_rev]; linarith,h⟩)

end Bulk.Scan
