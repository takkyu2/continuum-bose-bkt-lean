module

public import Bulk.PinnedBound
public import Bulk.LimitLower

/-! # Removing both mesh and interaction cutoffs in a winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

variable {L a c : ℝ} {v : Space → ℝ≥0∞}

theorem physical (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ P ≥ p₀,
      bound E L (gridKernel (ι := Fin n) (energy v L m)
        (1/T/(((2^P-1:ℕ):ℝ)+1)) (2^P-1)) a c) :
    bound E L (planeKernel (ι := Fin n) v L (1/T)) a c := by
  have ht := one_div_pos.mpr hT
  refine sub_nonneg.mp (LimitLower.nonneg_of_dyadic hv.measurable L ht
    (F := fun K : Tag.Kernel n => mass E L K longest + mass Set.univ L K (fun _ => 1)*c -
      mass E L K (fun _ => 1)*a) ?_ ?_)
  · intro Ks K hK hl
    exact ((tends E hL ht longest hK hl).add
      ((tends Set.univ hL ht (fun _ => 1) hK hl).mul_const _)).sub
      ((tends E hL ht (fun _ => 1) hK hl).mul_const _)
  intro m hm
  obtain ⟨p₀,hp₀⟩ := h m hm
  exact ⟨p₀,fun P hP => sub_nonneg.mpr (hp₀ P hP)⟩

def prob (D : Event) (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :=
  value D v L T (fun _ : Perm (Fin n) => 1)

lemma prob_all (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    prob Set.univ v L T n = 1 := by
  simp only [prob,value,ticket,Set.mem_univ,ite_true,one_mul,Tag.mean_const hv hL hT]

lemma normalized {E : Event} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : bound E L (planeKernel (ι := Fin n) v L (1/T)) a c) :
    prob E v L T n * a ≤ value E v L T (n := n) longest + c := by
  have hz := Tag.partition_pos hv hL hT n
  have he : c = prob Set.univ v L T n * c := by rw [prob_all hv hL hT,one_mul]
  rw [he]
  unfold prob
  rw [value_eq,value_eq,value_eq,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    mul_assoc,mul_assoc,← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hz.le

lemma prob_nn (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    0 ≤ prob E v L T n := by
  rw [prob,value_eq]
  exact div_nonneg (mul_nonneg (by positivity)
    (mass_nn E L (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT))
      (fun _ => zero_le_one))) (Tag.partition_pos hv hL hT n).le

end Bulk.Pinned
