module

public import Bulk.BrightDiagonal
public import Bulk.PinnedLimit
public import Bulk.FibreObserve

/-! # Normalization in an arbitrary winding event and removal of equal labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}
open Limit

variable {E : Event} {F G : Perm (Fin n) → ℝ}

def meanOn (v : Space → ℝ≥0∞) (L T : ℝ) (E : Event) (F : Perm (Fin n) → ℝ) :=
  value E v L T F / prob E v L T n

lemma mean_add (E : Event) (v : Space → ℝ≥0∞) (L T : ℝ) (F G : Perm (Fin n) → ℝ) :
    meanOn v L T E (fun π => F π + G π) = meanOn v L T E F + meanOn v L T E G := by
  simp only [meanOn,value_eq,Pinned.mass,add_mul,Finset.sum_add_distrib,mul_add,add_div]

lemma mean_scale (E : Event) (v : Space → ℝ≥0∞) (L T c : ℝ) (F : Perm (Fin n) → ℝ) :
    meanOn v L T E (fun π => c * F π) = c * meanOn v L T E F := by
  simp only [meanOn,value_eq,Pinned.mass,mul_assoc,← Finset.mul_sum]
  ring

lemma mean_const (he : 0 < prob E v L T n) (c : ℝ) :
    meanOn (n:=n) v L T E (fun _ => c) = c := by
  have h1 : meanOn (n:=n) v L T E (fun _ => 1) = 1 := div_self he.ne'
  simpa only [mul_one,h1] using mean_scale E v L T c (fun _ : Perm (Fin n) => 1)

lemma mean_mono (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (he : 0 < prob E v L T n) (hfg : ∀ π, F π ≤ G π) :
    meanOn v L T E F ≤ meanOn v L T E G := by
  rw [meanOn,meanOn,value_eq,value_eq]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Tag.partition_pos hv hL hT n).le) he.le
  exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hfg π)
    (weight_nn E L (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT)) _)

lemma point (w : Fin 3 → ℤ) (n : ℕ) : prob {w} v L T n = windProb v L T n w := by
  simp only [prob,value,ticket,Set.mem_singleton_iff,one_mul,windProb]

lemma single (w : Fin 3 → ℤ) (F : Perm (Fin n) → ℝ) :
    meanOn v L T {w} F = Half.Fibre.cond v L T w F := by rw [meanOn,point];rfl

lemma pairs (he : 0 < prob E v L T (n+1))
    (hd : δ ≤ 1/100) (hm : 1 ≤ δ*((n+1:ℕ):ℝ))
    (h : prob E v L T (n+1) * target δ (n+1) ≤ value E v L T (n:=n+1) same) :
    1/2-12*δ ≤ meanOn v L T E (Half.fraction (n:=n)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h₀ => by
    rw [h₀] at hm
    norm_num at hm
    linarith
  have h₁ : target δ (n+1) ≤ meanOn v L T E (n:=n+1) same :=
    (le_div_iff₀' he).mpr h
  rw [show (same (n:=n+1)) = fun π => ((n+1:ℕ):ℝ)*n*Half.fraction π + ((n+1:ℕ):ℝ)
    from funext (same_eq hn),mean_add,mean_scale,mean_const he] at h₁
  unfold Bright.target at h₁
  have hd' : 0 ≤ 1/2-12*δ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (n+1) (α:=ℝ))
  have h2 := mul_nonneg hd' (Nat.cast_nonneg (n+1) (α:=ℝ))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+1:ℕ):ℝ)*n)
  push_cast at *
  linarith only [h₁,h1,h2]

end Bulk.Agate
