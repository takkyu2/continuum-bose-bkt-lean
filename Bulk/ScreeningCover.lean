module

public import Bulk.TrackLaw

/-! # Covering simultaneous failures without independence -/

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


variable {F₀ F₁ : Risk n j}

def branch (F₀ F₁ : Risk n j) (I S : Finset Point) : Walk.Test n j :=
  if I.card ≤ 2*S.card then Loss F₀ S else Loss F₁ (I \ S)

lemma cover (he : ∀ W π P z, J₀ W π P z → F₀ W π P z ∨ F₁ W π P z)
    (I : Finset Point) (W : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j) :
    Loss J₀ I W π P ≤ ∑ S ∈ I.powerset, (1:ℝ≥0∞) * branch F₀ F₁ I S W π P := by
  let S := I.filter (F₀ W π P)
  refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_powerset.mpr
    (show S ⊆ I from filter_subset ..)))
  rw [one_mul,branch]
  unfold Loss Walk.miss
  by_cases hi : ∀ z ∈ I, J₀ W π P z
  · rw [ite_eq_left hi]
    split
    · exact (ite_eq_left (show ∀ z ∈ S, F₀ W π P z from fun _ hz => (mem_filter.mp hz).2)).symm.le
    have hh (z) (hz : z ∈ I \ S) : F₁ W π P z := by
      obtain ⟨hz,hx⟩ := mem_sdiff.mp hz
      exact (he _ _ _ _ (hi _ hz)).resolve_left (fun hw => hx (mem_filter.mpr ⟨hz,hw⟩))
    exact (ite_eq_left hh).symm.le
  rw [ite_eq_right hi]
  exact bot_le

lemma decreasing (hk : K ≤ 1) (hm : m ≤ n) : K^n ≤ K^m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  exact (mul_le_mul_right (pow_le_pow_left' hk l) _).trans (by rw [one_pow,mul_one])

lemma combine (hf : Event F₀) (hg : Event F₁)
    (he : ∀ W π P z, J₀ W π P z → F₀ W π P z ∨ F₁ W π P z)
    (hk : K ≤ 1)
    (h₁ : ∀ S ⊆ I, Walk.mean hv hL T α (Loss F₀ S) ≤ (K^2)^S.card * U)
    (h₂ : ∀ S ⊆ I, Walk.mean hv hL T α (Loss F₁ S) ≤ (K^2)^S.card * U) :
    Walk.mean hv hL T α (Loss J₀ I) ≤ (2*K)^I.card * U := by
  have hm (S) : Detect (branch F₀ F₁ I S) := by
    unfold branch
    split
    · exact hf.miss S
    exact hg.miss _
  refine le_trans (Walk.mono hv hL T α (cover he I)) ?_
  rw [Walk.linear hv hL T α (fun _ => 1) I.powerset (branch F₀ F₁ I) hm]
  refine le_trans (b:=∑ _s ∈ I.powerset, K^I.card * U) (sum_le_sum fun S hs => ?_) ?_
  · rw [one_mul,branch]
    have hx := mem_powerset.mp hs
    split
    · rename_i h
      refine le_trans (h₁ _ hx) (mul_le_mul_left ?_ _)
      rw [← pow_mul]
      exact decreasing hk h
    refine le_trans (h₂ _ sdiff_subset) (mul_le_mul_left ?_ _)
    rw [← pow_mul]
    exact decreasing hk (by rw [card_sdiff_of_subset hx];omega)
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_assoc]

end Bulk.Screening
