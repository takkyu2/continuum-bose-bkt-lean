module

public import Bulk.CordDamp

/-! # Rounding a torus to an integer number of cells in every direction -/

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


omit [NeZero g] in
lemma grid (hb : 0 < B) (hl : 180*B < L) (h₀ : 10*B*((g₀:ℝ)+1) ≤ L) :
    ∃ g : ℕ, ∃ _ : NeZero g, ∃ P, Dial.Grid g L B P ∧ g₀ ≤ g ∧ L ≤ 60*B*((g/2:ℕ):ℝ) := by
  let g := ⌊L/(10*B)⌋₊
  have hL : 0 < L := by linarith
  have h₁ : 10*B*g ≤ L := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have h₂ : L < ((g:ℝ)+1)*(10*B) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have h₃ : (g₀:ℝ) < (g:ℝ) := by
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_right hh hb.le]
  have h₄ : (2:ℝ) ≤ g := by
    by_contra! hh
    linarith [mul_lt_mul_of_pos_right hh hb]
  have h₅ : 2 ≤ g := by exact_mod_cast h₄
  letI : NeZero g := ⟨by omega⟩
  have hg : (0:ℝ) < g := by linarith
  refine ⟨g,inferInstance,L/(10*g),⟨hb,?_,?_,?_,hl⟩,
    (show g₀ < g by exact_mod_cast h₃).le,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₄ hb.le]
  · field_simp
  have h₆ : (g:ℝ) ≤ 3*((g/2:ℕ):ℝ) := by exact_mod_cast (show g ≤ 3*(g/2) by omega)
  linarith [mul_le_mul_of_nonneg_left h₆ hb.le,mul_le_mul_of_nonneg_left h₄ hb.le]

def amplitude (B d T : ℝ) (f : ℕ) := T*f/(11520*B*d*Real.pi^2)

omit [NeZero g] in
lemma scale (hb : 0 < B) (hd : 0 < d) (hT : 0 < T) (f : ℕ)
    (he : L ≤ 60*B*((g/2:ℕ):ℝ)) :
    amplitude B d T f * d*L*(192*Real.pi^2) ≤ T*((f*(g/2):ℕ):ℝ) := by
  have hπ := Real.pi_pos
  unfold amplitude
  push_cast
  field_simp
  nlinarith only [he,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg f),mul_le_mul_of_nonneg_left he (show 0 ≤ T*f by positivity)]

end Bulk.Cord
