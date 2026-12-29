module

public import Gas.DetachBlock
import BoseGas2D.Gas.LoopChainTools
import BoseGas2D.Gas.UnfoldGrid
import Gas.Disk

/-! # Summing the lifted return of a detached cycle -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam.Mesh
open Planar Cut LoopChain LoopBounds

variable (t : Mesh) {k l m : ℕ} [NeZero k] {u : ℝ}

theorem split_fn {I J S : Type} (g : I ⊕ J → S) :
    g = Sum.elim (fun i => g (Sum.inl i)) (fun j => g (Sum.inr j)) := by
  funext i
  cases i <;> rfl

theorem link_meas (w : Fin l → Fin 2 → ℤ) : Measurable (t.link w) := by
  have he : Measurable (t.endAt (finRotate l) w) := by unfold endAt; fun_prop
  exact (free_meas (ι := Fin l) (2/t.T)).comp
    (f := fun A => (A,t.endAt (finRotate l) w A)) (measurable_id.prodMk he)

theorem link_sum (A : Fin l → Plane) :
    ∑' w, t.link w A = links (hop t.L (2/t.T)) (finRotate l) A := by
  have hh : 0 < 2/t.T := by have := t.hT; positivity
  have hg (i : Fin l) (z : Fin 2 → ℤ) :
      A (finRotate l i) + period t.L z - A i = A (finRotate l i) - A i + period t.L z := by abel
  simp only [link,free,Unfold.ofReal_freeKernel hh,endAt,hg,links,hop,pheat]
  exact (Unfold.prod_tsum (fun i z => ENNReal.ofReal (heat (2/t.T)
    (A (finRotate l i) - A i + period t.L z)))).symm

def loop (l : ℕ) :=
  ∑' w : Fin l → Fin 2 → ℤ, ∫⁻ A, t.link w A ∂(Measure.pi fun _ => volume.restrict (cell t.L))

theorem loop_value (i : ℕ) :
    t.loop (i+1) =
      ENNReal.ofReal (t.L^2) * pheat t.L ((i:ℝ) * (2/t.T) + 2/t.T) 0 := by
  have hh : 0 < 2/t.T := by have := t.hT; positivity
  rw [loop,← lintegral_tsum fun w => (t.link_meas w).aemeasurable]
  simp_rw [link_sum,← Disk.closed_eq]
  exact Disk.closed_mass t.hL hh i

theorem loop_bound (hL : 1 ≤ t.L) (i : ℕ) :
    t.loop (i+1) ≤ ENNReal.ofReal (t.L^2) * ENNReal.ofReal (4*(t.T+1)) := by
  have ht := t.hT
  have hh : 0 < 2/t.T := by positivity
  rw [t.loop_value]
  refine mul_le_mul_right ((pheat_zero_le' t.hL (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_)) _
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (inv_le_one_of_one_le₀ (one_le_pow₀ hL))) (by norm_num)
  refine (inv_anti₀ hh (le_add_of_nonneg_left (by positivity))).trans ?_
  rw [inv_div]
  linarith

variable [NeZero l]

theorem joint (hL : t.L = k*u) (hu : 1 ≤ u) (B : ℝ) (σ : Perm (Fin m))
    (w : Fin l → Fin 2 → ℤ) (b : Fin m → Fin 2 → ℤ) (A : Fin l → Plane) (X : Fin m → Plane) :
    (∫⁻ P, t.density (sumCongr (finRotate l) σ) (Sum.elim w b) (Sum.elim A X) P *
      penalty k u B (Sum.inl 0) (sumCongr (finRotate l) σ) (Sum.elim A X) P) ≤
    (ENNReal.ofReal ((cost t.T B)^l) * t.link w A) * ∫⁻ Y, t.density σ b X Y := by
  have hm := IsInvariantKernel.measurable_right (t.density_meas σ b) X
  have hg : Measurable  (fun Y => ENNReal.ofReal (cost t.T B ^ l) * t.bare w A Y) :=
    (t.bare_meas w A).const_mul _
  have he : ENNReal.ofReal ((cost t.T B)^l) * t.link w A =
      ∫⁻ Y, ENNReal.ofReal ((cost t.T B)^l) * t.bare w A Y := by
    rw [lintegral_const_mul _ (t.bare_meas w A),t.integrate_bare]
  rw [he,volume_pi,volume_pi,volume_pi,← lintegral_sum_mul (fun _ => volume) hg hm]
  refine lintegral_mono fun P => ?_
  exact (show _ ≤ _ from by
    have hp := t.path_detach hL hu B σ w b A (fun i => P (.inl i)) X (fun i => P (.inr i))
    rw [← split_fn] at hp
    exact hp)

def passive (σ : Perm (Fin m)) (b : Fin m → Fin 2 → ℤ) (X : Fin m → Plane) :=
  ∫⁻ Y, t.density σ b X Y

theorem raw_block (hL : t.L = k*u) (hu : 1 ≤ u) (B : ℝ) (σ : Perm (Fin m)) :
    t.raw (sumCongr (finRotate l) σ)
      (penalty k u B (Sum.inl 0) (sumCongr (finRotate l) σ)) ≤
      ENNReal.ofReal ((cost t.T B)^l) * t.loop l * t.raw σ (fun _ _ => 1) := by
  let ν := volume.restrict (cell t.L)
  let L (w : Fin l → Fin 2 → ℤ) :=
    ∫⁻ A, ENNReal.ofReal ((cost t.T B)^l) * t.link w A ∂(Measure.pi fun _ => ν)
  let R (b : Fin m → Fin 2 → ℤ) := ∫⁻ X, t.passive σ b X ∂(Measure.pi fun _ => ν)
  have h1 : ENNReal.ofReal ((cost t.T B)^l) * t.loop l = ∑' w, L w := by
    simp only [L,ν,loop,lintegral_const_mul _ (t.link_meas _),ENNReal.tsum_mul_left]
  have h2 : t.raw σ (fun _ _ => 1) = ∑' b, R b := by simp only [raw,R,ν,passive,mul_one]
  rw [h1,h2,← tsum_sum_mul]
  refine tsum_le_tsum fun b => ?_
  have hm : Measurable (t.passive σ (fun i => b (.inr i))) :=
    (t.density_meas σ _).lintegral_prod_right'
  have hn : Measurable (fun A => ENNReal.ofReal (cost t.T B ^ l) *
      t.link (fun i => b (.inl i)) A) := (t.link_meas _).const_mul _
  unfold L R
  rw [← lintegral_sum_mul (fun _ => ν) hn hm]
  refine lintegral_mono fun P => ?_
  have hp := t.joint hL hu B σ (fun i => b (.inl i)) (fun i => b (.inr i))
    (fun i => P (.inl i)) (fun i => P (.inr i))
  rw [← split_fn,← split_fn] at hp
  exact hp

end BoseGas2D.Gas.Seam.Mesh
