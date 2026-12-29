module

public import Bulk.FoyerMesh

/-! # Taking all sufficiently fine meshes at fixed volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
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
variable {κ₀ : ℝ}


def charge (g : ℕ) [NeZero g] (n k : ℕ) (T H b : ℝ) :=
  ENNReal.ofReal ((n:ℝ) * (64*b^3) + H⁻¹ * (n * (((k+1:ℕ):ℝ) * (1/T)))) *
    (Fintype.card (Vertex g):ℝ≥0∞)

theorem late (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hG : Dial.Grid g L B P₀) (hx : B ≤ X) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hy : 0 < y₀)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y₀) n c k)
    (hc : Feasible v C R L T r s A H b q (Arcade.limit D) k)
    (ht : 45*B ≤ s*√(((k+1:ℕ):ℝ)*(1/T))) (hr : 0 < r) (hl : r ≤ L)
    (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) (hb : Relay.CutBound g p η κ₀)
    (hγ : Real.exp (-y₀) ≤ η^4) :
    ∀ᶠ j in atTop,
      let Z := sample hv hL T n j (fun _ _ => 1)
      lowerScore g κ₀ * Z * Atrium.volume B ≤
        2 * (ENNReal.ofReal Atrium.count *
          (ENNReal.ofReal α * opened v L (Porch.tick T j) (Kernel.cutoff hv hL) n j) +
          charge g n k T H (b/3) * Z) := by
  have hz := Quay.unit hv hL hT n
  filter_upwards [Track.rare hG hx ha ha' hy he,hc,
    hz.eventually (gt_mem_nhds (show Surf.Z v L T n < ∞ from ENNReal.ofReal_lt_top))]
    with j hj hq hfin
  obtain ⟨a,ha''⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (k+1)*(j+1) ≠ 0 from by positivity)
  have ht' : 45*B ≤ s*√(duration (Porch.tick T j) a) := by
    rw [Cabin.total ha''.symm,Porch.tick_full]
    exact ht
  have hh := mesh hv hL (hq a ha''.symm) hG ht' hr hl hu hH hD hm hκ ha ha' hb hγ
    (ne_of_lt hfin) hj
  simpa only [Atrium.charge,Atrium.loss,Porch.tick_full,charge] using hh

end Bulk.Foyer
