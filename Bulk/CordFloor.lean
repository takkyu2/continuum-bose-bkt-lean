module

public import Bulk.CordBound

/-! # Converting a response coefficient to a stiffness bound -/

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
variable {a₀ : ℝ}


lemma Strong.tighten (he : Strong v b L T a₀ n) (hL : 0 < L) (hc : C*d ≤ a₀*b) :
    Strong v d L T C n := by
  intro z θ hz
  refine le_trans ?_ (he z θ hz)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hL.le) (sq_nonneg _)) (sq_nonneg _)

lemma Strong.twist (he : Strong v d L T C n) (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (hc : 0 < C) (hn : (n:ℝ)+1 ≤ 2*d*L^3) :
    twistBounds v d L T n C := by
  intro z
  exact ⟨Vector.lower hv hL hT n z hc hn (he z),he z⟩

lemma coeff (hT : 0 < T) (hd : 0 < d) (hb : d ≤ b) (hA : 0 < A)
    (hf : C*(11520*A*Real.pi^2) ≤ f) :
    C*T/√d*d ≤ amplitude (A/√b) b T f*b := by
  have hπ := Real.pi_pos
  have hb₀ := hd.trans_le hb
  calc
    _ = C*(T*√d) := by field_simp;rw [Real.sq_sqrt hd.le]
    _ ≤ (f/(11520*A*Real.pi^2))*(T*√d) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hf) (by positivity)
    _ ≤ (f/(11520*A*Real.pi^2))*(T*√b) := by gcongr
    _ = _ := by unfold amplitude;field_simp

end Bulk.Cord
