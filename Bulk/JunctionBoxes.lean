module

public import Bulk.CountedClose

/-! # Uniform estimates that persist to arbitrarily large periodic boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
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
variable {θ ζ y J W₀ : ℝ}


def Funds (hv : IsRepulsive v) (d T A X H D α ζ y : ℝ) (c k : ℕ) :=
  ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b r : ℝ),
    d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 = ζ →
    5*r+3*(A/√d) ≤ 2*(X/√d) → Cane.Separated L (X/√d) O →
    (∀ i, Metric.ball (O i) (A/√d) ⊆ cell L) →
    ∀ᶠ j in atTop, sample hv hL T n j
      (Road.bill L (Porch.tick T j) (A/√d) r (1/√d) H b D c α O (k+1)) ≤
      fac (-(m*(Road.packing (3*X) A*y)))*sample hv hL T n j (fun _ _ => 1)

def Earn (v : Space → ℝ≥0∞) (d T x : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Paid v d L T x n

lemma boxes (hv : IsRepulsive v) (hT : 0 < T) (hd : 0 < d)
    (hh : Tune g p c s C θ H ε q y)
    (ha : 1 ≤ A) (hx : A ≤ X) (ht : 45*(A/√d) ≤ s*√(((k+1:ℕ):ℝ)*(1/T)))
    (hα : 0 < α) (hα' : α ≤ 1) (hη : 0 < η) (he₀ : η*α ≤ fraction A g*√d)
    (hb : 0 < b) (hb' : b ≤ 1/√d) (hb₃ : d*b^3 = ζ)
    (hr : 5*r+3*(A/√d) ≤ 2*(X/√d))
    (hc : ∀ L, 2*√(1+((k+1:ℕ):ℝ)*(1/T)) < L → Feasible v C R L T r s θ H b q D k)
    (he : Funds hv d T A X H D α ζ y c k) :
    Earn v d T (η^2/2) := by
  unfold Earn
  unfold Funds at he
  filter_upwards [he,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (10*(A/√d)),
    eventually_gt_atTop (2*√(1+((k+1:ℕ):ℝ)*(1/T))),
    eventually_ge_atTop 1,eventually_ge_atTop (4/(η^2*d*α))] with L h hL hl hl' h₅ h₆
  refine uniform_close hv hL hT hd hh ha hx hl ht hα hα' hη he₀ h₅ h₆ (hc L hl') ?_
  intro n h₁ h₂ m O hm ho
  exact h hL n m O b r h₁ h₂ hm hb hb' hb₃ hr ho

end Bulk.Junction
