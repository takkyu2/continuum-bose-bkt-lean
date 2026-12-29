module

public import Bulk.FoyerScore
public import Bulk.TrackLate

/-! # Observed masks and unbiased cuts on the discretized Bose gas -/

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


lemma tally {ι : Type} [Fintype ι] (w f g : ι → ℝ≥0∞) {x y z u : ℝ≥0∞}
    (hw : ∑ i, w i = 1) (hh : ∀ i, f i * x ≤ 2*(y*g i + z*u)) :
    (∑ i, w i * f i) * x ≤ 2*(y*(∑ i, w i * g i) + z*u) := by
  have he (i : ι) : w i * f i * x ≤ 2*(y*(w i * g i) + w i * (z*u)) := by
    rw [mul_assoc]
    refine (mul_le_mul_right (hh i) (w i)).trans_eq ?_
    rw [mul_left_comm (w i) 2,mul_add,mul_left_comm (w i) y]
  rw [sum_mul]
  refine (sum_le_sum (s:=univ) fun i _ => he i).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,hw,one_mul]

lemma mesh (hv : IsRepulsive v) (hL : 0 < L)
    (F : Loose ha v C R L (Porch.tick T j) r s A H (b/3) q (Arcade.limit D))
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration (Porch.tick T j) a))
    (hr : 0 < r) (hl : r ≤ L) (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hb : Relay.CutBound g p η κ₀)
    (hγ : Real.exp (-y₀) ≤ η^4)
    (hz : sample hv hL T n j (fun _ _ => 1) ≠ ∞)
    (hf : ∀ I : Finset (Vertex g), Walk.mean hv hL T α (Loss (n:=n) (j:=j)
      (risk L (Porch.tick T j) B r u H b D c k (Avenue.center P₀)) (I.image Rail.index)) ≤
        (fac (-y₀))^I.card * sample hv hL T n j (fun _ _ => 1)) :
    let Z := sample hv hL T n j (fun _ _ => 1)
    lowerScore g κ₀ * Z * Atrium.volume B ≤
      2 * (ENNReal.ofReal Atrium.count *
        (ENNReal.ofReal α * opened v L (Porch.tick T j) (Kernel.cutoff hv hL) n j) +
        Atrium.charge g n k j (Porch.tick T j) H (b/3) * Z) := by
  intro Z
  let J : Walk.Risk n j := risk L (Porch.tick T j) B r u H b D c k (Avenue.center P₀)
  have he : Walk.Event J := Walk.event _ _ _ _ _ _ _ _ _ _ _
  have hs := Track.sum_mass (hv:=hv) (hL:=hL) (T:=T) g he ha₀ ha₁
  have hm₁ := good_score hb (Track.mass g hv hL T α J) (hs.trans_ne hz) (fun I => by
    rw [Track.subset_mass he,hs]
    refine (hf I).trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_pow ((Real.exp_pos _).le.trans hγ)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hγ) _)
  rw [hs,Track.law he] at hm₁
  refine le_trans (mul_le_mul_left hm₁ _) ?_
  rw [← open_mean hv.measurable ha₀ ha₁ _ _ _ _ _ k]
  have hw := Sail.law (ι:=Fin n) ha₀ ha₁
  exact tally _ _ _ (by rw [← ENNReal.ofReal_sum_of_nonneg (fun W _ => hw.nn W),hw.prob,
    ENNReal.ofReal_one]) fun W =>
    comparison F (Kernel.cutoff hv hL) hG ht hr hl hu hH hD hm hκ W

end Bulk.Foyer
