module

public import Bulk.GlowCap
public import Bulk.ScanReserve
public import Bulk.FlagProbabilityMarks
public import Bulk.BeaconCount

/-! # All the strongly good starting legs in a box can contribute -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}
    {P Q : Arms n j} {B : Place n}
    {i t : Fin n} {A E σ : Finset (Fin n)}


variable [NeZero X.N]
open FlagProbability

abbrev Cell (N : ℕ) := Fin 3 → ZMod N

def score (X : Par) (P Q : Arms n j) (B : Place n) (i : Fin n) :=
  avg (markWeight X.α) (fun σ => chosen i (robust X σ P Q B))

omit [NeZero X.N] in
lemma score_nn (ha : 0 ≤ X.α) (hb : X.α ≤ 1) (P Q : Arms n j) (B : Place n) (i : Fin n) :
    0 ≤ score X P Q B i :=
  (marks_unit ha hb).nonneg (fun _ => chosen_nn _ _)

lemma length_side (X : Par) [NeZero X.N] : X.L / X.N = X.s :=
  mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

def ready (X : Par) [NeZero X.N] (ρ c C : ℝ) (P Q : Arms n j) (B : Place n) (x : Cell X.N) :=
  Scan.Plentiful X.v ρ X.L X.h X.r₀ (X.ν/2) c C X.m P Q B x

def box (X : Par) (P : Arms n j) (x : Cell X.N) :=
  Finset.univ.filter fun i => boxOf X.L X.N (P i 0) = x

lemma local_score (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ)
    {x : Vertex X.N} (hx : ready X ρ c C P Q B (vertexBox x))
    (hi : i ∈ strongLegs P Q B X.v X.L X.h X.r₀ (X.ν/2) X.m x) :
    (1-δ)*X.α ≤ score X P Q B i := by
  have h1 := hx.1.2.1
  have h2 := hx.1.2.2
  rw [length_side] at h1 h2
  refine capped_le (A:=nearLegs X.L (fun i => P i 0) x) (E:=nearLegs X.L B x)
    ha hb hK hδ h1 h2 hi ?_
  intro σ hs hA hB
  have hm := mem_strongMarked P Q B hL le_rfl hν hs hA hB
  rw [length_side] at hm
  have hh := mem_strong.mp (show i ∈ strong X P Q B σ x from hm)
  exact Finset.mem_filter.mpr ⟨hh.1,hh.2.2⟩

lemma sum_local_score (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ) (hd : δ ≤ 1)
    {x : Cell X.N} (hx : ready X ρ c C P Q B x) :
    (1-δ)*X.α * (box X P x).card ≤
      (∑ i ∈ box X P x, score X P Q B i) + (1-δ)*X.α * (4*c*(ρ*X.s^3)) := by
  obtain ⟨u,rfl⟩ : ∃ u : Vertex X.N, x = vertexBox u := by
    refine ⟨(x 0,x 1,x 2),?_⟩
    funext l
    fin_cases l <;> rfl
  let S := strongLegs P Q B X.v X.L X.h X.r₀ (X.ν/2) X.m u
  have hs : S ⊆ box X P (vertexBox u) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  have h1 : ((box X P (vertexBox u)).card : ℝ) ≤ S.card + 4*c*(ρ*X.s^3) := by
    have h2 := hx.2
    conv_rhs at h2 => rhs; rw [length_side]
    exact h2
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hd) ha)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => score_nn ha hb P Q B i))) le_rfl
  have h2 := Finset.sum_le_sum (s:=S) fun _ hi => local_score hL hν ha hb hK hδ hx hi
  rwa [Finset.sum_const,nsmul_eq_mul,mul_comm _ ((1-δ)*X.α)] at h2

end Bulk.Glow
