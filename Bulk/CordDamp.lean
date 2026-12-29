module

public import Bulk.CableLimit
public import Bulk.TwistLower
public import Bulk.TwistCube
public import Gas.Suppress

/-! # All twists follow from the integrated one-component phase loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cord
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
open Track
variable {g₀ : ℕ} {d₀ : ℝ}


omit [NeZero g] in
lemma discount (z : Space) (i : Fin 3) (hi : |z i| ≤ 1/2) (g f : ℕ) :
    1 - Track.gap g f (Vector.tail 1 f g) z i ≤
      Real.exp (-((f*(g/2):ℕ):ℝ)*(z i)^2 / 16) := by
  have he := BoseGas2D.Gas.Phase.suppress (f*(g/2)) (by norm_num : (0:ℝ) < 1)
    (t:=1) (by norm_num) (z:=Vector.pole z i) (by simpa using hi)
  simp only [pow_one,div_one,Vector.component] at he
  rw [Track.gap,Vector.tail,div_one]
  linarith

def Strong (v : Space → ℝ≥0∞) (d L T a : ℝ) (n : ℕ) :=
  ∀ (z : Space) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) →
    a*d*L*‖z‖^2*θ^2 ≤ -T*Real.log ((twistedZ v L T (n+1) z θ).re /
      (partitionFunction v L T (n+1) 0).re)

omit [NeZero g] in
lemma strong (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d) (ha : 0 < A)
    (hg : A*d*L*(192*Real.pi^2) ≤ T*((f*(g/2):ℕ):ℝ))
    (ht : 128*(1/T) ≤ L^2)
    (hh : ∀ᶠ j in atTop, ∀ (z : Space) (i : Fin 3), |z i| ≤ 1/2 →
      ENNReal.ofReal (Track.gap g f (Vector.tail 1 f g) z i) *
          sample hv hL T (n+1) j (fun _ _ => 1) ≤ sample hv hL T (n+1) j (Track.lossAt L z)) :
    Strong v d L T A n := by
  intro z θ hz
  obtain ⟨w,i,hw,hw',he⟩ := Vector.choose_axis z θ hz
  have hp := Tag.partition_pos hv hL hT (n+1)
  have hx := (Cable.transfer hv hL hT ht (n+1) w (hh.mono fun _ hj => hj w i hw)).trans
    (mul_le_mul_of_nonneg_right (discount w i hw g f) hp.le)
  rw [← he] at hx
  have hm := Real.log_le_log (div_pos (Vector.all_angles hv hL hT (n+1) z θ).1 hp)
    ((div_le_iff₀ hp).mpr hx)
  rw [Real.log_exp] at hm
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hT.le))
  linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ A*d*L by positivity),
    mul_le_mul_of_nonneg_right hg (sq_nonneg (w i))]

end Bulk.Cord
