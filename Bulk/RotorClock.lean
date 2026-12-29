module

public import Bulk.RotorTail
public import Bulk.RotorDefect

/-! # Iterating the trace inequality without assuming independence in time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical BoseGas2D.Gas.Block BoseGas2D.Gas.Cut
open scoped ENNReal

variable {z : Space} {u v J r s t : ℕ} {f : ℝ → ℝ}
    {G E : Type} [Group G] [Countable G] [MeasurableSpace E]
    {act : G → E → E} {ω : G → ℝ} {μ ν : Measure E} {c : ℝ≥0∞}
    {K M R H Q D V : E → E → ℝ≥0∞} {P Y : ℕ → E → E → ℝ≥0∞}

lemma clock [SFinite ν] (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J)
    (hH : Covers z u ω act (Y r) H)
    (hb : ∀ A B, mass act (Y r) A B ≤ 1 * H A B + D A B) :
    ∃ V, Covers z (t*u) ω act (Y (t*r)) V ∧
      pair ν (mass act (Y r)) (mass act (Y (J-r))) ≤
        pair ν V (mass act (Y (J-t*r))) + (t:ℝ≥0∞) * pair ν D (mass act (Y (J-r))) := by
  let P (i : ℕ) := mass act (Y i)
  have hm (i k : ℕ) (hi : 1 ≤ i) (hk' : 1 ≤ k) :=
    mass_chain hF (hk i) (hk k) (hcomp i k hi hk')
  have hp := fun i => measurable_mass hF (hk i)
  induction t, ht using Nat.le_induction with
  | base =>
    rw [one_mul,one_mul,Nat.cast_one,one_mul]
    refine ⟨H,hH,?_⟩
    simpa only [one_mul] using pair_split ν hH.meas (hp (J-r)) ENNReal.one_ne_top hb
      (H:=P (J-r)) (fun _ _ => le_rfl)
  | succ t ht ih =>
    rw [Nat.succ_mul,add_comm] at hJ
    have hs := Nat.mul_pos ht hr
    obtain ⟨V,hV,h⟩ := ih (by omega)
    obtain ⟨Q,hQ,he⟩ := hH.chain hV hF (hk r) (hk (t*r)) (hf r) hω (hcomp _ _ hr hs)
    rw [Nat.succ_mul,Nat.succ_mul,add_comm (t*u),add_comm (t*r)]
    refine ⟨Q,hQ,h.trans ?_⟩
    have hi := pay_step (P:=P) hF.ne_zero hF.ne_top hp hm hH.meas hV.meas hV.le hb he hr hs hJ
    refine (add_le_add hi le_rfl).trans_eq ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc,add_comm (pair ν D _)]

lemma time_average [SFinite ν] (hF : IsFold act μ ν c) (hk : ∀ i, IsInvariantKernel act (Y i))
    (hf : ∀ i A B, mass act (Y i) A B ≠ ∞)
    (hω : ∀ h k, ω (h*k) = ω h + ω k)
    (hcomp : ∀ i k, 1 ≤ i → 1 ≤ k → ∀ A B, Y (i+k) A B = ∫⁻ x, Y i A x * Y k x B ∂μ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J)
    (hH : Covers z u ω act (Y r) H)
    {δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (he : (t:ℝ)*δ ≤ 1/2)
    (hz : (∫⁻ A, mass act (Y J) A A ∂ν) ≠ ∞)
    (hE : ENNReal.ofReal (1-δ) * pair ν (mass act (Y r)) (mass act (Y (J-r))) ≤
      pair ν H (mass act (Y (J-r))))
    (hp : Cost z (t*u) f) :
    ENNReal.ofReal (1/2:ℝ) * (∫⁻ A, mass act (Y J) A A ∂ν) ≤
      ∫⁻ A, ∑' g, Y J A (act g A) * ENNReal.ofReal (f (ω g)) ∂ν := by
  have hj := (Nat.le_mul_of_pos_left r ht).trans_lt hJ
  have hc := hcomp r (J-r) hr (by omega)
  rw [Nat.add_sub_of_le hj.le] at hc
  have hZ : c * (∫⁻ A, mass act (Y J) A A ∂ν) =
      pair ν (mass act (Y r)) (mass act (Y (J-r))) := by
    rw [← lintegral_const_mul' _ _ hF.ne_top]
    exact lintegral_congr fun A => mass_chain hF (hk r) (hk (J-r)) hc A A
  let D (A B : E) := mass act (Y r) A B - H A B
  have hD (A B : E) : H A B + D A B = mass act (Y r) A B :=
    add_tsub_cancel_of_le (hH.le A B)
  have hb (A B : E) : mass act (Y r) A B ≤ 1 * H A B + D A B := by rw [one_mul,hD]
  obtain ⟨V,hV,h⟩ := clock hF hk hf hω hcomp hr ht hJ hH hb
  have hfin := hZ ▸ ENNReal.mul_ne_top hF.ne_top hz
  have hcost := defect ν hd hd1 hfin hE hD
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top,mul_left_comm,hZ]
  exact (retain he hfin hcost h).trans
    (close hF hk hf hω hcomp (Nat.mul_pos ht hr) hJ hV hp)

end Bulk.Roll
