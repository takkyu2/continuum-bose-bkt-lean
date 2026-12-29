module

public import Bulk.TrackLaw
public import Bulk.TrackSelect

/-! # Rarity of the joint absence of physical endpoint pairs -/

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


lemma rare (hG : Dial.Grid g L B P₀) (hx : B ≤ X) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hy : 0 < y₀)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y₀) n c k) :
    ∀ᶠ j in atTop, ∀ I : Finset (Vertex g),
      Walk.mean hv hL T α (Loss (n:=n) (j:=j)
        (risk L (Porch.tick T j) B r u H b D c k (Avenue.center P₀)) (I.image Rail.index)) ≤
      (fac (-y₀))^I.card * sample hv hL T n j (fun _ _ => 1) := by
  rw [Filter.eventually_all]
  intro I
  have hb := hG.pos
  rcases I.eq_empty_or_nonempty with h|hi
  · subst I
    filter_upwards with j
    simp only [image_empty,card_empty,pow_zero,one_mul]
    unfold Loss Walk.miss
    simp only [notMem_empty,IsEmpty.forall_iff,implies_true,ite_true]
    exact (Walk.constant hv hL T ha ha' (n:=n) (j:=j) (fun _ _ => 1)).le
  obtain ⟨m,Z,hm,hc,hz,hw⟩ := Track.choose hb hx hL (by linarith [hG.large])
    hG (Dial.subset I) (hi.image _)
  rw [card_image_of_injective _ Rail.index_inj] at hc
  have hZ (i : Fin m) : Metric.ball (Z i) B ⊆ cell L := by
    obtain ⟨z,hz,he⟩ := hw i
    rw [he]
    exact (Metric.ball_subset_ball hG.lo).trans (Avenue.ball (hb.trans_le hG.lo)
      (show 10*P₀*((g:ℝ)^1) ≤ L by rw [pow_one,hG.fits]) (Dial.subset I hz))
  filter_upwards [he m Z hm hz hZ] with j hj
  refine (Walk.subset hv hL T n j c k ha ha' _ _ _ _ _ _ _ hw).trans (hj.trans ?_)
  refine mul_le_mul_left ?_ _
  rw [fac,fac,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hc hy.le]))

end Bulk.Track
