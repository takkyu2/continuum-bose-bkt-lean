module

public import Bulk.ScanSupply
public import Bulk.Environment
public import Bulk.EnvironmentGood

/-! # A reserve from counts, short visits and two conditional energy tests -/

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

/-- A reserve with control of every discarded starting leg in the box. -/
def Plentiful (v : Space → ℝ≥0∞) (ρ L h ζ ν c₁ C₂ : ℝ) (m : ℕ) {k : ℕ} [NeZero k] {n j' : ℕ}
    (P Q : Fin n → Fin (j' + 1) → Space) (b : Fin n → Space) (x : Fin 3 → ZMod k) : Prop :=
  IsReserved v ρ L h ζ ν c₁ C₂ m P Q b x ∧
    ((Finset.univ.filter fun i => boxOf L k (P i 0) = x).card : ℝ) ≤
      (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
        IsStrong v L h m (L / k) ζ ν P Q b i).card + 4 * c₁ * (ρ * (L / k) ^ 3)

variable [ThermalWindow]

set_option maxHeartbeats 600000 in
theorem plentiful (hv : IsRepulsive v) (hr : ∀ y, 1 < ‖y‖ → v y = 0) (hn : 0 < ν) (hn1 : ν ≤ 1)
    {ζ₀ c C K : ℝ} {B : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h) (m : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hK : 256 * energyUnit ≤ K) (hB : armBudget c C K D ≤ B)
    (hs : IsScale ρ L K B k ((j + 1) * h))
    (hz : 0 < ζ) (hr1 : ζ ≤ L / k) (ha : 140608 * C * ρ * ζ ^ 3 ≤ ν/2)
    (hE : IsGoodEnvironment ρ L ζ₀ c C (c / 200) D h P Q b x)
    (hP : ((failed (account (charge hv L hh m j) ζ (7*(1024*K)) ν) (limit c C*(ρ*(L/k)^3))
      (extend P (fun l => Q l 0)) x).card : ℝ) ≤ c/200*(ρ*(L/k)^3))
    (hQ : ((failed (account (charge hv L hh m j) ζ (7*(1024*K)) ν) (limit c C*(ρ*(L/k)^3))
      (extend Q b) x).card : ℝ) ≤ c/200*(ρ*(L/k)^3)) :
    Plentiful v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m P Q b x := by
  have hs0 : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hs1 : 1 ≤ L / k := by
    have h1 := hK.trans hs.side_lower
    have hbig := side_large h1
    nlinarith
  have hs2 : (L / k) ^ 2 ≤ 1024 * K := by
    have h1 := hs.side_upper
    linarith [side_small (sq_nonneg _) h1, sq_nonneg (L / k)]
  have hside : 2 < L := by
    have hbig := side_large (hK.trans hs.side_lower)
    have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.one_le
    nlinarith [div_le_self hL.le hk]
  obtain ⟨ht, hd, hb⟩ := Reserve.budget hc hC hs0 hs1 (by positivity : 0 < (j + 1 : ℝ) * h) hs2 hB hs.time_upper

  have harea : 140608 * (C * (ρ * (L / k) ^ 3)) * ζ ^ 3 ≤ ν/2 * (L / k) ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right ha (pow_nonneg hs0.le 3)]
  have hD' : 6 * (L/k) < 7*(1024*K) := by nlinarith
  have hM : 0 ≤ C * (ρ * (L / k) ^ 3) := by positivity
  have hnum : ((2 * (60 : ℕ) + 1 : ℝ)) ^ 3 = 121 ^ 3 := by norm_num
  have hmany := supply (A:=limit c C*(ρ*(L/k)^3)) (ε:=c/200*(ρ*(L/k)^3))
         (P:=P) (Q:=Q) (b:=b) (x:=x) (d:=D*√((j+1:ℝ)*h))
        hv hr hL hh hs1 ht m hd hn hn1 hD' hz hr1 hM
        (fun y hy => (hE.counts (fun i => Q i 0) (by simp) y hy).2.1) harea
        (fun y hy => (hE.counts (fun i => P i 0) (by simp) y hy).2.1)
        (by unfold limit; linarith only [show 0 ≤ c * (ρ * (L / k)^3) by positivity])
        hE.long_first hE.long_second hP hQ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ hmany
    · have h1 := (hE.counts (fun i => P i 0) (by simp) x (self_mem_boxNear 200 x)).1
      linarith only [h1,show 0 ≤ c * (ρ * (L / k)^3) by positivity]
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM (fun i => P i 0) x
      fun y hy => (hE.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM b x
      fun y hy => (hE.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1
  · linarith only [hmany,show 0 ≤ c * (ρ * (L / k)^3) by positivity]

set_option maxHeartbeats 600000 in
theorem reserve (hv : IsRepulsive v) (hr : ∀ y, 1 < ‖y‖ → v y = 0) (hn : 0 < ν) (hn1 : ν ≤ 1)
    {ζ₀ c C K : ℝ} {B : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h) (m : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hK : 256 * energyUnit ≤ K) (hB : armBudget c C K D ≤ B)
    (hs : IsScale ρ L K B k ((j + 1) * h))
    (hz : 0 < ζ) (hr1 : ζ ≤ L / k) (ha : 140608 * C * ρ * ζ ^ 3 ≤ ν/2)
    (hE : IsGoodEnvironment ρ L ζ₀ c C (c / 200) D h P Q b x)
    (hP : ((failed (account (charge hv L hh m j) ζ (7*(1024*K)) ν) (limit c C*(ρ*(L/k)^3))
      (extend P (fun l => Q l 0)) x).card : ℝ) ≤ c/200*(ρ*(L/k)^3))
    (hQ : ((failed (account (charge hv L hh m j) ζ (7*(1024*K)) ν) (limit c C*(ρ*(L/k)^3))
      (extend Q b) x).card : ℝ) ≤ c/200*(ρ*(L/k)^3)) :
    IsReserved v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m P Q b x := by
  exact (plentiful hv hr hn hn1 hρ hL hh m hc hC hD hK hB hs hz hr1 ha hE hP hQ).1

end Bulk.Scan
