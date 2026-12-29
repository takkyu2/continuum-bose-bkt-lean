module

public import Bulk.ScreeningCover
public import Bulk.RejectionGrid
public import Bulk.TrackRare

/-! # The simultaneous shortage bound in the canonical law -/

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

omit [NeZero g] in
lemma paid (hv : IsRepulsive v) (hL : 0 < L)
    (F : Kiln.Plan ha v C R L (Porch.tick T j) r s A H (b/3) M (Hearth.capacity D) ε ξ q)
    (hd : 0 ≤ D) (hG : Dial.Grid g L B P₀)
    (ht : 45*B ≤ s*√(duration (Porch.tick T j) a)) (hr : 4*r < L) (hu : u ≤ B)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1)
    (hc : 0 < c) (hγ : 2*ξ*D ≤ (c:ℝ)*γ) (hI : I ⊆ region g 1) :
    Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (excess L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀)) I) ≤
        (ENNReal.ofReal γ)^I.card * sample hv hL T n j (fun _ _ => 1) := by
  rw [← Walk.constant hv hL T ha₀ ha₁ (n:=n) (j:=j) (fun _ _ => 1), Walk.mean, Walk.mean,mul_sum]
  refine sum_le_sum fun W _ => ?_
  rw [mul_left_comm (ENNReal.ofReal γ ^ I.card)]
  exact mul_le_mul_right (Rejection.grid F hd (by linarith [F.guard.radius,F.reach])
    (by linarith only [hu,ht,hG.pos]) (hG.sites le_rfl) (ht.trans F.ratio) hI hc hγ
    (Kernel.cutoff hv hL) W) _

omit [NeZero g] in
lemma subset_index (hI : I ⊆ W₁.image Rail.index) :
    ∃ J : Finset (Vertex g), J.image Rail.index = I := by
  refine ⟨W₁.filter (fun i => Rail.index i ∈ I),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  intro hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hI hz)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩

lemma twice (y₀ : ℝ) : fac (-(2*y₀)) = (fac (-y₀))^2 := by
  rw [fac,fac,pow_two,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

lemma rare (hv : IsRepulsive v) (hL : 0 < L)
    (F : Kiln.Plan ha v C R L (Porch.tick T j) r s A H (b/3) M (Hearth.capacity D) ε ξ q)
    (hd : 0 ≤ D) (hG : Dial.Grid g L B P₀)
    (ht : 45*B ≤ s*√(duration (Porch.tick T j) a)) (hr : 4*r < L) (hu : u ≤ B)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1)
    (hc : 0 < c) (hy : 0 < y₀) (hξ : 2*ξ*D ≤ (c:ℝ)*Real.exp (-(2*y₀)))
    (hf : ∀ I : Finset (Vertex g), Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (risk L (Porch.tick T j) B r u H b D (4*c) k (Avenue.center P₀)) (I.image Rail.index)) ≤
        (fac (-(2*y₀)))^I.card * sample hv hL T n j (fun _ _ => 1)) (V₀ : Finset (Vertex g)) :
    Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (absent L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀)) (V₀.image Rail.index)) ≤
        (2*fac (-y₀))^V₀.card * sample hv hL T n j (fun _ _ => 1) := by
  have hk : fac (-y₀) ≤ 1 := by
    rw [fac,ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [← card_image_of_injective V₀ Rail.index_inj]
  refine Screening.combine (Walk.event L (Porch.tick T j) B r u H b D (4*c) k (Avenue.center P₀))
    (excess_meas L (Porch.tick T j) B r s u H b D ε c k (Avenue.center P₀))
    (fun _ _ _ _ hh => or_iff_not_imp_left.mpr fun h => ⟨hh,h⟩) hk ?_ ?_
  · intro S hs
    obtain ⟨J,rfl⟩ := subset_index hs
    rw [card_image_of_injective _ Rail.index_inj,← twice]
    exact hf J
  intro S hs
  rw [← twice]
  exact paid hv hL F hd hG ht hr hu ha₀ ha₁ hc hξ (hs.trans (Dial.subset V₀))

end Bulk.Screening
