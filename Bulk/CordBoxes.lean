module

public import Bulk.CordTune
public import Bulk.CordGrid

/-! # Passing to the physical response at every sufficiently large side length -/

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


def Paid (v : Space → ℝ≥0∞) (d L T a : ℝ) (n : ℕ) :=
  d*L^3/2 ≤ (n+1:ℝ) → (n+1:ℝ) ≤ d*L^3 → Strong v d L T a n

def Earn (v : Space → ℝ≥0∞) (d T a : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Paid v d L T a n

set_option maxHeartbeats 400000 in
lemma boxes (hv : IsRepulsive v) (hT : 0 < T) (hd : 0 < d)
    (hh : Cord.Tune c f s C θ H q y₀) (hf : 1 ≤ f)
    (ha : 1 ≤ A) (hx : A ≤ X) (ht : 45*(A/√d) ≤ s*√(((k+1:ℕ):ℝ)*(1/T)))
    (hα : 0 < α) (hα' : α ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/√d) (hb₃ : d*b^3 = ζ)
    (hr : 5*r+3*(A/√d) ≤ 2*(X/√d))
    (hc : ∀ L, 2*√(1+((k+1:ℕ):ℝ)*(1/T)) < L → Feasible v C R L T r s θ H b q D k)
    (he : Junction.Funds hv d T A X H D α ζ y₀ c k) :
    Earn v d T (amplitude (A/√d) d T f) := by
  obtain ⟨p,g₀,η,ε,γ,hm,hγ,hmk⟩ := hh.setup
  have ha₀ := zero_lt_one.trans_le ha
  have hf₀ : 0 < f := hf
  have hπ := Real.pi_pos
  unfold Earn
  unfold Junction.Funds at he
  filter_upwards [he,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (180*(A/√d)),
    eventually_ge_atTop (10*(A/√d)*((g₀:ℝ)+1)),eventually_gt_atTop (2*√(1+((k+1:ℕ):ℝ)*(1/T))),
    eventually_ge_atTop 1,eventually_ge_atTop (128*(1/T)),eventually_gt_atTop (4*r)]
    with L h hL hl₁ hl₂ hl₃ hl₄ hl₅ hl₆ n h₁ h₂
  obtain ⟨g,inst,P,hG,hg,hg'⟩ := grid (by positivity) hl₁ hl₂
  refine strong hv hL hT hd (by unfold amplitude;positivity) (scale hG.pos hd hT f hg') (by nlinarith only [hl₄,hl₅]) ?_
  refine Track.late (u:=1/√d) hv hL hT hG (div_le_div_of_nonneg_right hx (by positivity)) hα.le hα'
    hh.y_pos ?_ (hc L hl₃) ht hl₆ (div_le_div_of_nonneg_right ha (by positivity)) hm (hmk g hg) hγ
  rw [Junction.packing hd ha₀]
  intro m O h₃ ho
  exact h hL (n+1) m O b r (by push_cast;exact h₁) (by push_cast;exact h₂) h₃ hb hb' hb₃ hr ho

end Bulk.Cord
