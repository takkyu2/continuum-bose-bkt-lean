module

public import Bulk.ScreeningRare
public import Bulk.TrackMesh
public import Bulk.SmithGrid

/-! # Phase comparison for screened endpoint pairs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Screening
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
open Rejection Track
variable {γ ξ τ₀ : ℝ} {i₀ : Fin 3}

lemma mesh (hv : IsRepulsive v) (hL : 0 < L)
    (F : Kiln.Plan ha v C R L (Porch.tick T j) r s A H (b/3) M (Hearth.capacity D) ε ξ q)
    (hd : 0 ≤ D)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration (Porch.tick T j) a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Anvil.Terms (p*f) c s C A H q η τ₀)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hmask : Vector.MaskBound g p f η γ δ)
    (hγ : 2*Real.exp (-y₀) ≤ γ)
    (hz : sample hv hL T n j (fun _ _ => 1) ≠ ∞)
    (hf : ∀ I : Finset (Vertex g), Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (absent L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀)) (I.image Rail.index)) ≤
        (2*fac (-y₀))^I.card * sample hv hL T n j (fun _ _ => 1)) (z : Space)
    (i : Fin 3) (hi : |z i| ≤ 1/2) :
    ENNReal.ofReal (gap g f δ z i) * sample hv hL T n j (fun _ _ => 1) ≤
      sample hv hL T n j (lossAt L z) := by
  let J : Walk.Risk n j := absent L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀)
  have he : Walk.Event J := absent_meas L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀)
  have hs := sum_mass (hv:=hv) (hL:=hL) (T:=T) g he ha₀ ha₁
  have hm₁ := hmask (mass g hv hL T α J) (hs.trans_ne hz) (fun I => by
    rw [subset_mass he,hs]
    refine (hf I).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_pow ((mul_pos two_pos (Real.exp_pos _)).le.trans hγ)]
    have hh := ENNReal.ofReal_le_ofReal hγ
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at hh
    exact pow_le_pow_left' hh _) z i hi
  rw [hs,Track.law he] at hm₁
  refine hm₁.trans ?_
  rw [← Walk.constant hv hL T ha₀ ha₁ (lossAt L z)]
  exact sum_le_sum fun W _ => mul_le_mul_right (Smith.comparison F (Kernel.cutoff hv hL) hd
    hG ht hr hu hm (Vector.angular p f z i hi) (fun _ _ => rfl) W) _

end Bulk.Screening
