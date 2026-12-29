module

public import Bulk.RelaySuccess

/-! # Volume-independent mean overlap on a cubic grid with sparse erasures -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Bulk.Cubic Layers FlagMix
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p q c : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

theorem Safe.mean {P : Mask n → Prop} {a : ℝ} {f : Mask n → ℝ} (h : Safe μ (1/2) P)
    (ha : 0 ≤ a) (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, P m → a ≤ f m) :
    1/2 * a ≤ ∫ m, f m ∂μ := by
  let G := {m | P m}
  have hG : 1/2 ≤ μ.real G := by
    have hu := measureReal_union_le (μ := μ) G (Gᶜ)
    rw [Set.union_compl_self,probReal_univ] at hu
    change μ.real Gᶜ ≤ 1/2 at h
    linarith
  have hi (m) : G.indicator (fun _ => a) m ≤ f m := by
    by_cases he : m ∈ G
    · rw [Set.indicator_of_mem he]
      exact hg m he
    rw [Set.indicator_of_notMem he]
    exact hf m
  refine le_trans ?_ (integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..) hi)
  rw [integral_indicator_const _ MeasurableSet.of_discrete,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hG ha

def gain (M : ℕ) (c : ℝ) := 1/2 * (((M+M+1:ℕ):ℝ) / 4 * (1/(2*ceiling c)))

theorem gain_pos (M : ℕ) (c : ℝ) : 0 < gain M c := by
  unfold gain ceiling
  positivity

theorem open_mean (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ tiny*q) (hp8 : p ≤ 1/8)
    (her : ErasureBound p μ) (hc : 0 < c) (h : planarInput n M c q) (hn : 2 ≤ n)
    (x y : Vertex n) :
    gain M c ≤ ∫ m, openScore (M+M+1) m x y ∂μ := by
  let z : Ends n := fun b => if b then y else x
  have he (v : Vertex n) : Safe μ p fun m => m (v,.east) = false := by
    simpa [Safe] using her {(v,.east)}
  have hs := (success z hp hq hpq her hc h hn).both ((he x).both (he y))
  have ht := hs.map (show 1/4 + (p+p) ≤ 1/2 by linarith) (fun _ hx => hx)
  refine ht.mean (by unfold ceiling; positivity) (fun _ => openScore_nonneg ..) ?_
  intro m hm
  rw [openScore,if_pos hm.2,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left hm.1 (by positivity)

theorem variance_more (m : Mask n) :
    condVariance M m ≤ condVariance (M+M+1) m := by
  rw [Nat.add_assoc]
  refine le_trans (le_add_of_nonneg_right ?_) (Groups.superadditive m M (M+1))
  unfold condVariance coinMean
  positivity

theorem bulk_mix :
    ∃ (M : ℕ) (p c g : ℝ) (k₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < c ∧ 0 < g ∧
      ∀ (k : ℕ) [NeZero k], k₀ ≤ k → GridLower.MixBounds k M p (p^4) (k*c) g := by
  obtain ⟨M,q,c,n₀,hM,hq,hc,h⟩ := Planar.exists_current_bounds (1/10) (by norm_num)
  let p := min (tiny*q/2) (1/16)
  have ht := tiny_pos
  have hp : 0 < p := by unfold p; positivity
  have hp8 : 2*p ≤ 1/8 := by linarith [show p ≤ 1/16 from min_le_right _ _]
  have hpq : 2*p ≤ tiny*q := by linarith [show p ≤ tiny*q/2 from min_le_left _ _]
  have hpq' : 2*p ≤ q := hpq.trans (mul_le_of_le_one_left hq.le tiny_le)
  have hp1 : p < 1 := by linarith
  refine ⟨M+M+1,p,c,gain M (c/2),max 2 n₀,by omega,hp,hp1,hc,gain_pos ..,fun k inst hk w hw hf => ?_⟩
  obtain ⟨hk2,hkn⟩ := max_le_iff.mp hk
  have hi : planarInput k M (c/2) q := by
    intro ν hν he x y
    rw [show 2 * (c/2) = c by ring]
    exact (h k hkn ν he).1 x y
  have hr := fun V => toReal_rare (by positivity : 0 ≤ p ^ 4) hw V (hf V)
  have hh : ∀ F, 0 ≤ (w F).toReal := fun _ => ENNReal.toReal_nonneg
  refine ⟨ofReal_mul_sum_le hw (by positivity) ?_,fun x y => ofReal_mul_sum_le hw (gain_pos ..).le ?_⟩
  · refine le_sum_worstMean hp.le hp1.le hpq' _ ?_ hh hr
    intro ν hν he
    have hv := variance_bound (n := k) (M := M) (c := c)
      (fun μ _ he => (h k hkn μ he).2) ν he
    exact hv.trans (integral_mono (Integrable.of_finite ..) (Integrable.of_finite ..) variance_more)
  · refine le_sum_worstMean hp.le hp1.le le_rfl _ ?_ hh hr
    intro ν hν he
    exact open_mean (by positivity) hq hpq hp8 he (half_pos hc) hi hk2 x y

end Bulk.Relay
