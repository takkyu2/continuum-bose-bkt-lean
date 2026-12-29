module

public import Bulk.RibbonHeat
public import Bulk.RibbonFace
public import Bulk.HalfGaussian

/-! # A comparison at total time k plus one step, independent of the mesh -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped ENNReal NNReal
open LoopBounds Half

variable {L η : ℝ} {v : Space → ℝ≥0∞} {j k : ℕ}

def extra (j k : ℕ) (η : ℝ) : ℝ≥0 := (η * (dt j + k)).toNNReal

def prefixWeight (L : ℝ) (x : Leg j) := vol (cellLegs L j) * (LoopBounds.inner L (dt j) x).toReal

def edge (L : ℝ) (t : ℝ≥0) (x z : Leg j) :=
  (hop L (dt j + t) (x (Fin.last j)) (z 0)).toReal

lemma prefix_nn (L : ℝ) (x : Leg j) : 0 ≤ prefixWeight L x :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma line_eq (L : ℝ) (t : ℝ≥0) (x z : Leg j) :
    line L j t x z = prefixWeight L x * edge L t x z := by
  simp [line,raw,LoopBounds.arc,prefixWeight,edge,ENNReal.toReal_mul,mul_assoc]

lemma edge_le (hL : 0 < L) (hη : 0 < η) (x y z : Leg j)
    (hd : ‖x (Fin.last j)-y (Fin.last j)‖ ≤ η * Real.sqrt k) :
    edge L k x z ≤ cost η * edge L (extra j k η+k) y z := by
  have hp := dt_pos j
  have ht : 0 < dt j + k := by positivity
  have hx := hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show (k:ℝ) ≤ dt j + k by linarith)) hη.le)
  have he := cell_shift L ht hη hx (z 0)
  have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (pheat_ne_top hL (by positivity) _)) he
  have hu : dt j + ((extra j k η + k:ℝ≥0):ℝ) = (1+η)*(dt j + k) := by
    rw [NNReal.coe_add,NNReal.coe_natCast,extra,Real.coe_toNNReal _ (by positivity)]
    ring
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Half.cost_pos hη).le] at hc
  rw [edge,edge,NNReal.coe_natCast,hu]
  exact hc

lemma near_heat (hv : Measurable v) (hL : 0 < L) (hη : 0 < η) (m : ℕ)
    {c : ℝ} (h₁ : cost η ≤ c) (h₂ : cost η ^ 2 ≤ c) (x y : Leg j)
    (hd : ‖x (Fin.last j)-y (Fin.last j)‖ ≤ η * Real.sqrt k) :
    Near (heatFlow hv hL m j) k (extra j k η) c x y := by
  let u := extra j k η
  have hp := Half.cost_pos hη
  have hx := prefix_nn L x
  have hy := prefix_nn L y
  have h0 (x : Leg j) : ‖x (Fin.last j)-x (Fin.last j)‖ ≤ η * Real.sqrt k := by
    simp only [sub_self,norm_zero]; positivity
  have ed (x z : Leg j) (t : ℝ≥0) : 0 ≤ edge L t x z := ENNReal.toReal_nonneg
  have ht (z w z' w' : Leg j)
      (ha : edge L k x z ≤ cost η * edge L (u+k) x z' ∧
        edge L k y w ≤ cost η * edge L (u+k) y w' ∨
       edge L k x z ≤ cost η * edge L (u+k) y w' ∧
        edge L k y w ≤ cost η * edge L (u+k) x z') :
      line L j k x z * line L j k y w ≤ c * (line L j (u+k) x z' * line L j (u+k) y w') := by
    have ha' : edge L k x z * edge L k y w ≤
        cost η ^ 2 * (edge L (u+k) x z' * edge L (u+k) y w') := by
      rcases ha with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
        exact (mul_le_mul ha hb (ed _ _ _) (mul_nonneg hp.le (ed _ _ _))).trans_eq (by ring)
    have hh := mul_le_mul_of_nonneg_left
      (ha'.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (ed _ _ _) (ed _ _ _))))
      (mul_nonneg hx hy)
    simp only [line_eq]
    linarith only [hh]
  constructor
  · intro z
    change line L j _ _ _ ≤ c * line L j _ _ _
    rw [line_eq,line_eq,mul_left_comm c]
    exact mul_le_mul_of_nonneg_left
      ((edge_le hL hη x x z (h0 x)).trans (mul_le_mul_of_nonneg_right h₁ (ed _ _ _))) hx
  · exact fun z w => ht z w z w (.inl ⟨edge_le hL hη x x z (h0 x),edge_le hL hη y y w (h0 y)⟩)
  · exact fun z w => ht z w w z (.inr ⟨edge_le hL hη x y z hd,
      edge_le hL hη y x w (by rwa [norm_sub_rev])⟩)

end Bulk.Ribbon
