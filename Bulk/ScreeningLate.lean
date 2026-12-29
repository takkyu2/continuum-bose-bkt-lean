module

public import Bulk.ScreeningMesh

/-! # Screened phase estimate for sufficiently fine time slices -/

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

def Ready (v : Space → ℝ≥0∞) (C R L T r s A H b M D ε ξ q : ℝ) (k : ℕ) :=
  ∀ᶠ j in atTop, ∀ (a : ℕ) (ha : a+1 = (k+1)*(j+1)),
    Kiln.Plan ha v C R L (Porch.tick T j) r s A H (b/3) M (Hearth.capacity D) ε ξ q

theorem late (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hG : Dial.Grid g L B P₀) (hx : B ≤ X) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hy : 0 < y₀)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*(2*y₀)) n (4*c) k)
    (hc : Ready v C R L T r s A H b M D ε ξ q k)
    (hd : 0 ≤ D) (hξ : 2*ξ*D ≤ (c:ℝ)*Real.exp (-(2*y₀)))
    (ht : 45*B ≤ s*√(((k+1:ℕ):ℝ)*(1/T))) (hr : 4*r < L) (hu : u ≤ B)
    (hm : Anvil.Terms (p*f) c s C A H q η τ₀) (hmask : Vector.MaskBound g p f η γ δ)
    (hγ : 2*Real.exp (-y₀) ≤ γ) :
    ∀ᶠ j in atTop, ∀ (z : Space) (i : Fin 3), |z i| ≤ 1/2 →
      ENNReal.ofReal (gap g f δ z i) * sample hv hL T n j (fun _ _ => 1) ≤
        sample hv hL T n j (lossAt L z) := by
  have hz := Quay.unit hv hL hT n
  filter_upwards [Track.rare hG hx ha ha' (mul_pos two_pos hy) he,hc,
    hz.eventually (gt_mem_nhds (show Surf.Z v L T n < ∞ from ENNReal.ofReal_lt_top))]
    with j hj hq hfin
  obtain ⟨a,ha''⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (k+1)*(j+1) ≠ 0 from by positivity)
  have ht' : 45*B ≤ s*√(duration (Porch.tick T j) a) := by
    rw [Cabin.total ha''.symm,Porch.tick_full]
    exact ht
  have F := hq a ha''.symm
  exact Screening.mesh hv hL F hd hG ht' hr hu hm ha ha' hmask hγ (ne_of_lt hfin)
    (Screening.rare hv hL F hd hG ht' hr hu ha ha' hm.count hy hξ hj)

end Bulk.Screening
