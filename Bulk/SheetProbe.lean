module

public import Bulk.SheetTrial
public import Bulk.ShiftMinimum
public import Gas.MaskBound

/-! # The same planar extraction works for all admissible finite-valued functions -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Finset Classical
open scoped ENNReal
open Planar Phase
open Bulk.RelayShift (Pairs Hits factor flipAvg pool avg)
variable {n b M u : ℕ} [NeZero n] {m : Mask n} {z : Plane}
open Bulk.Roll (Short extract_one)
open Bulk.RelayShift (many_nn pool_ge)
open Bulk.RelayShift (finite_values)
open FlagMix

def fee (M : ℕ) (z : Plane) (m : Mask n) : ℝ :=
  if good M z m then (63/64:ℝ)^2 else 0

lemma fee_pos (M : ℕ) (z : Plane) (m : Mask n) : 0 ≤ fee M z m := by
  unfold fee
  split <;> positivity

def probe (M : ℕ) {f : ℝ → ℝ} (hf : Short (pad z) u f)
    (hu : 63/64 ≤ factor b u) : Test (M*(2*b)) where
  z := z
  jump _ _ := 0
  still _ := rfl
  pay := f
  meas := hf.meas
  nonneg := hf.nn
  zero := hf.zero
  minimum := by
    intro X S H
    have h := finite_values S H hf.fin
    have hn : h.toFinset.Nonempty := ⟨_,h.mem_toFinset.mpr ⟨0,rfl⟩⟩
    obtain ⟨v,hv,hb⟩ := exists_min_image h.toFinset id hn
    obtain ⟨a,rfl⟩ := h.mem_toFinset.mp hv
    exact ⟨a,fun b => hb _ (h.mem_toFinset.mpr ⟨b,rfl⟩)⟩
  budget := fee M z
  pos := fee_pos M z
  valid := by
    intro n _ A g
    simp only [lineSum,zero_mul,sum_const_zero,add_zero]
    unfold fee
    split
    · rename_i hv
      exact extract_plane (by norm_num) hv hu (f:=fun y => f (y.1 - g y.2))
        (fun _ => hf.nn _) (flip_floor hf g)
    rw [mul_zero]
    exact sum_nonneg fun _ _ => hf.nn _

def Adequate (n : ℕ) [NeZero n] (M : ℕ) (p q : ℝ) : Prop :=
  ∀ w : Finset (Vertex n) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ U : Finset (Vertex n), ∑ F with U ⊆ F, w F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ∀ z : Plane, ENNReal.ofReal (3/4:ℝ) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (fee M z))

theorem adequate :
    ∃ (M : ℕ) (p q : ℝ) (k : ℕ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧
      ∀ (n : ℕ) [NeZero n], k ≤ n → Adequate n M p q := by
  obtain ⟨M,p,k,hM,hp,hp1,h⟩ := most_good
  refine ⟨M,p/2,(p/2)^2,k,hM,by positivity,by linarith,by positivity,
    fun n _ hn w hw hrare z => ?_⟩
  refine ofReal_mul_sum_le hw (by norm_num) ?_
  refine le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
    (fee M z) (fun μ _ hμ => ?_) (fun F => ENNReal.toReal_nonneg)
    (fun U => toReal_rare (by positivity) hw U (hrare U))
  let B := {m : Mask n | ¬ good M z m}
  have hm : MeasurableSet B := (Set.toFinite _).measurableSet
  have he : fee M z (n := n) = Bᶜ.indicator (fun _ => (63/64:ℝ)^2) := by
    ext m
    simp [Set.indicator,fee,B]
  rw [he,integral_indicator_const _ hm.compl,smul_eq_mul,probReal_compl_eq_one_sub hm]
  have hv : μ.real B ≤ 1/32 := h n hn μ hμ z
  linarith

end BoseGas2D.Gas.Sheet
