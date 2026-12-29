module

public import Bulk.TrackRare

/-! # Bound on the circular phase loss on each sufficiently fine mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Track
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


def gap (g f : ℕ) (δ : ℝ) (z : Space) (i : Fin 3) :=
  (1-δ)*(1-rate (Vector.pole z i) ^ (f*(g/2)))

def lossAt (L : ℝ) (z : Space) (π : Perm (Fin n)) (P : Paths n j) :=
  ENNReal.ofReal (loss (Gauge.phase L z π P))

lemma mesh (hv : IsRepulsive v) (hL : 0 < L)
    (F : Loose ha v C R L (Porch.tick T j) r s A H (b/3) q D)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration (Porch.tick T j) a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Terms (p*f) c s C A H q η ε)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hmask : Vector.MaskBound g p f η γ δ)
    (hγ : Real.exp (-y₀) ≤ γ)
    (hz : sample hv hL T n j (fun _ _ => 1) ≠ ∞)
    (hf : ∀ I : Finset (Vertex g), Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (risk L (Porch.tick T j) B r u H b D c k (Avenue.center P₀)) (I.image Rail.index)) ≤
        (fac (-y₀))^I.card * sample hv hL T n j (fun _ _ => 1)) (z : Space)
    (i : Fin 3) (hi : |z i| ≤ 1/2) :
    ENNReal.ofReal (gap g f δ z i) * sample hv hL T n j (fun _ _ => 1) ≤
      sample hv hL T n j (lossAt L z) := by
  let J : Walk.Risk n j := risk L (Porch.tick T j) B r u H b D c k (Avenue.center P₀)
  have he : Walk.Event J := Walk.event _ _ _ _ _ _ _ _ _ _ _
  have hs := sum_mass (hv:=hv) (hL:=hL) (T:=T) g he ha₀ ha₁
  have hm₁ := hmask (mass g hv hL T α J) (hs.trans_ne hz) (fun I => by
    rw [subset_mass he,hs]
    refine (hf I).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_pow ((Real.exp_pos _).le.trans hγ)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hγ) _) z i hi
  rw [hs,law he] at hm₁
  refine hm₁.trans ?_
  rw [← Walk.constant hv hL T ha₀ ha₁ (lossAt L z)]
  exact sum_le_sum fun W _ => mul_le_mul_right (Gauge.comparison F (Kernel.cutoff hv hL)
    hG ht hr hu hm (Vector.angular p f z i hi) (fun _ _ => rfl) W) _

end Bulk.Track
