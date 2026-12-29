module

public import Bulk.DilateBounds
public import Bulk.DilateDensity
public import Bulk.Condensate

/-! # Transporting density, condensate and cycle estimates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

lemma lower_matrix (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T) {d : ℝ}
    (hγ : ∀ x y, d * (ρ / b^3) ≤
      (densityMatrix w (b*L) (T/b^2) n x y).re) (x y : Space) :
    d * ρ ≤ (densityMatrix v L T n x y).re := by
  have hm := hγ (b • x) (b • y)
  rw [density hb hv hw h hL hT,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hm
  field_simp at hm
  exact hm

theorem order (hb : 0 < b) (hv : IsRepulsive v) (hw : IsRepulsive w)
    (h : related b v w) (hL : 0 < L) (hT : 0 < T)
    {a d c : ℝ} (hd : 0 < d) (hn : (n+1:ℝ) ≤ 2 * ρ * L^3)
    (ho : orderBounds w (ρ / b^3) (b*L) (T/b^2) n a d c) :
    orderBounds v ρ L T n a d c := by
  obtain ⟨hz,hf,hγ,_,_,hp,ht,he⟩ := ho
  rw [partition hb hv hw h hL hT] at hz
  rw [fraction hb hv hw h hL hT] at hf
  rw [pairProbability,average hb hv hw h hL hT] at hp
  rw [tagMean,average hb hv hw h hL hT] at ht
  rw [average hb hv hw h hL hT] at he
  have hlo := lower_matrix hb hv hw h hL hT (n:=n) (ρ:=ρ) (d:=d)
    (fun x y => (hγ x y).2.1)
  refine ⟨hz,hf,fun x y => ⟨(Kernel.density_bounds hv hL hT n x y).1,hlo x y,
    (Kernel.density_bounds hv hL hT n x y).2.2⟩,?_,mode_upper hv hL hT n,hp,ht,he⟩
  refine le_trans ?_ (mode_lower hv hL hT n _ (hlo 0))
  linarith [mul_le_mul_of_nonneg_left hn hd.le]

end Bulk.Dilate
