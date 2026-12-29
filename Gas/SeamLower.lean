-- Portions adapted from BoseGas2D.Gas.GridLowerAssembly by Dave Goel, copyright 2026, Apache-2.0.
-- Modified to test the crossing number at a fixed intermediate time.
module

public import Gas.Mesh
public import Gas.SeamTest
public import BoseGas2D.Gas.GridLowerAssembly
import BoseGas2D.Gas.GridLowerMeasurable
public import BoseGas2D.Gas.GridLowerWeights

/-! # A lower bound for the circular loss of a full physical path -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam

open Cut Limit Planar GridLower Phase FlagMix RingTest

variable {v : ℝ → ℝ≥0∞} {k : ℕ} [NeZero k] {u T r₀ ν α q₁ p q : ℝ}
  {m n j j' M K₁ M₁ d s : ℕ}

def payment (u a : ℝ) (d : ℕ) (f : Vertex k) (π : Perm (Fin n)) (A Y : Fin n → Plane) :=
  ENNReal.ofReal (loss (a * totalJump d f π (boxes k u A) (boxes k u Y)))

theorem payment_meas (u a : ℝ) (d : ℕ) (f : Vertex k) (π : Perm (Fin n)) :
    Measurable (Function.uncurry (payment u a d f π)) :=
  boxes_meas u (fun A Y => ENNReal.ofReal (loss (a * totalJump d f π A Y)))

theorem first (t : Mesh) (hL : t.L = k*u) (hu : 0 < u) (hj : 2*t.r ≤ t.j)
    (a : ℝ) (d : ℕ) (f : Vertex k) {H : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hH : ∀ A b (g : (Fin n → Plane) → ℝ), Measurable g →
      (∀ y (σ : Perm (Fin n)) (w : Fin n → Fin 2 → ℤ),
        g (fun i => y (σ i) + period t.L (w i)) = g y) →
      H A b ≤ ∫⁻ y, middleDensity t.v t.L t.T t.m t.j t.r A b y *
        ENNReal.ofReal (loss (phase u a d f A y - g y))) :
    (n ! : ℝ≥0∞)⁻¹ * restMean t.v t.L t.T t.m t.j t.r H ≤
      t.total n (payment u a d f) := by
  rw [t.total_eq (payment u a d f) (payment_meas u a d f)]
  refine mul_le_mul_right (lintegral_mono fun A => ?_) _
  have hF := isFold_move t.hL n
  have hk := fun i => isInvariant_arms (n := n) t.hv t.L t.hT t.m t.j i
  have hc := arms_comp (n := n) t.hv t.L t.hT t.m t.j t.hr
    (show 1 ≤ t.j + 1 - 2*t.r by omega)
    (show t.back = t.r + (t.j + 1 - 2*t.r) by unfold Mesh.back; omega)
  have hi (g : Move n) (X Y : Fin n → Plane) :
      phase u a d f (move t.L g X) (move t.L g Y) = phase u a d f X Y := by
    rw [hL,phase_move hu]
  have hw (b : Fin n → Plane) : restWeight t.v t.L t.T t.m t.j t.r b A =
      Block.mass (move t.L) (armsKernel t.v t.L t.T t.m t.j (t.j+1-2*t.r)) b A :=
    (tsum_move fun g => armsKernel t.v t.L t.T t.m t.j (t.j+1-2*t.r) b (move t.L g A)).symm
  simp_rw [hw]
  refine (Block.closed_cut hF (hk t.r) (hk _) (hk t.back) hc (phase_meas ..) hi A
    (Phase.finite t.hv t.hL t.hT t.m t.j n t.r A) (phase_self ..)
    (fun b g hg hinv => hH A b g hg fun y σ w => hinv y ⟨σ,w⟩)).trans_eq ?_
  refine tsum_congr fun g => lintegral_congr fun Y => ?_
  have he := phase_total hu a d f g A Y
  rw [← hL] at he
  rw [he]
  rfl

def MaskGain (M : ℕ) (p q : ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ (s d : ℕ) (hs : 1 ≤ s),
    8 * Planar.scale (s-1) < d → d ≤ k/2 → ∀ (f : Vertex k) (w : Finset (Vertex k) → ℝ≥0∞),
    ∑ F, w F ≠ ⊤ → (∀ U : Finset (Vertex k), ∑ F with U ⊆ F, w F ≤
      ENNReal.ofReal (q ^ U.card) * ∑ F, w F) →
    ENNReal.ofReal (1/128) * ∑ F, w F ≤
      ∑ F, w F * ENNReal.ofReal (worstMean p F (observe M d f hs).budget)

theorem mask_gain : ∃ (M : ℕ) (p q : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧ MaskGain M p q := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := robust
  refine ⟨M,p/2,(p/2)^2,hM,by positivity,by linarith,by positivity,
    fun k _ hk s d hs hl hd f w hw hrare => ?_⟩
  simp_rw [observe_budget]
  refine ofReal_mul_sum_le hw (by norm_num) ?_
  exact le_sum_worstMean (by positivity : 0 ≤ p/2) (by linarith) (by linarith : 2*(p/2) ≤ p)
    _ (h k hk s d hs hl hd f) (fun F => ENNReal.toReal_nonneg)
    (fun U => toReal_rare (by positivity) hw U (hrare U))

set_option maxHeartbeats 600000 in
theorem grid (hv : IsRepulsive v) (hu : 1 ≤ u) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (hmask : MaskGain M p q) (hk : 2 ≤ k)
    {w : Finset (Vertex k) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hw : IsExtraction v k u (1 / T / (j + 1)) r₀ ν α q₁ p m j' n M K₁ M₁ w)
    (hrare : ∀ U : Finset (Vertex k), gridMean v (k * u) T m (fun w : Legs (n + 1) j =>
      flagBound v k u (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ U.card))
    (hs : 1 ≤ s) (hl : 8 * Planar.scale (s-1) < d) (hd : d ≤ k/2) (f : Vertex k) :
    let t : Mesh := ⟨v,k*u,T,m,j,j'+1,hv.measurable,by have := NeZero.pos k; positivity,hT,
      by omega,by omega⟩
    ENNReal.ofReal (1/128) * gridPart v (k*u) T m j (n+1) ≤
      t.total (n+1) (payment u (smallAngle s) d f) := by
  intro t
  have hu0 : 0 < u := by linarith
  have hL : 0 < (k : ℝ) * u := mul_pos (by exact_mod_cast NeZero.pos k) hu0
  let W (F : Finset (Vertex k)) := restMean v (k * u) T m j (j' + 1) (w F)
  have htot : ∑ F, W F = ((n + 1)! : ℝ≥0∞) * gridPart v (k * u) T m j (n + 1) :=
    sum_restMean hv hL hT hj Finset.univ hw.measurable hw.total
  have hfin : ∑ F, W F ≠ ⊤ := by
    rw [htot]
    exact gridPart_ne_top hv.measurable hL hT m j (n + 1)
  have hflags : ∀ U : Finset (Vertex k),
      ∑ F with U ⊆ F, W F ≤ ENNReal.ofReal (q ^ U.card) * ∑ F, W F := by
    intro U
    rw [htot]
    exact sum_restMean_le hv hL hT hj _ hw.measurable
      (measurable_flagBound_prod hv.measurable k u (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ U)
      (fun A B => hw.flags A B U) (hrare U)
  let cost (F : Finset (Vertex k)) := ENNReal.ofReal (worstMean p F (observe M d f hs).budget)
  let H := fun A B => ∑ F, w F A B * cost F
  have hcost : restMean v (k*u) T m j (j'+1) H = ∑ F, W F * cost F := by
    unfold H
    rw [restMean_sum hv.measurable Finset.univ (w := fun F A B => w F A B * cost F)
      (fun F => (hw.measurable F).mul_const _)]
    exact Finset.sum_congr rfl fun F _ => restMean_mul_const ENNReal.ofReal_ne_top
  refine le_trans ?_ (first t rfl hu0 hj _ d f (H := H) ?_)
  · have he := hmask k hk s d hs hl hd f W hfin hflags
    rw [htot] at he
    change _ ≤ ((n+1)! : ℝ≥0∞)⁻¹ * restMean v (k*u) T m j (j'+1) H
    rw [hcost]
    have hF := isFold_move hL (n+1)
    refine le_trans ?_ (mul_le_mul_right he _)
    rw [mul_left_comm (ENNReal.ofReal _),← mul_assoc,ENNReal.inv_mul_cancel hF.ne_zero hF.ne_top,one_mul]
  · intro A B g hg hgi
    refine (hw.variance A B (observe M d f hs) g hg hgi).trans_eq ?_
    refine lintegral_congr fun y => ?_
    rw [phase_score]
    rfl

end BoseGas2D.Gas.Seam
