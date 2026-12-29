module

public import Bulk.GlowMeas
public import Bulk.GlowTail
public import Bulk.EnvironmentMean

/-! # Charge for bad cells and shortfalls of good cells in the original ensemble -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}


variable [NeZero X.N]

def Fair (X : Par) [NeZero X.N] (ρ T c C θ : ℝ) (n : ℕ) (hj : 2*(j+1) ≤ J) :=
  ∀ U : Finset (Cell X.N), gridMean X.v X.L T X.m (fun w : Legs n J =>
    if ∀ x ∈ U, ¬ ready X ρ c C (firsts hj w) (seconds hj w) (ends hj w) x then 1 else 0)
      ≤ ENNReal.ofReal (θ^U.card)

def Second (v : Space → ℝ≥0∞) (L T ρ D : ℝ) (m n k J : ℕ) :=
  ∀ x : Cell k, gridMean v L T m (fun w : Legs n J =>
    ENNReal.ofReal ((boxCount L k {x} (fun i => w i 0):ℝ)^2)) ≤
    ENNReal.ofReal (D*(ρ*(L/k)^3)^2)

variable {hj : 2*(j+1) ≤ J}

lemma Fair.one (h : Fair X ρ T c C θ n hj) (x : Cell X.N) :
    gridMean X.v X.L T X.m (fun w : Legs n J =>
      if ¬ ready X ρ c C (firsts hj w) (seconds hj w) (ends hj w) x then 1 else 0)
        ≤ ENNReal.ofReal θ := by
  simpa using h {x}

lemma Fair.budget (h : Fair X ρ T c C θ n hj) (hv : IsRepulsive X.v)
    (hL : 0 < X.L) (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ)
    (hμ : 0 < ρ*X.s^3) (ht : θ ≤ tolerance D δ) (h2 : Second X.v X.L T ρ D X.m n X.N J)
    (x : Cell X.N) :
    gridMean X.v X.L T X.m (fun w : Legs n J =>
      bill X ρ c C δ (firsts hj w) (seconds hj w) (ends hj w) x) ≤
        ENNReal.ofReal (2*δ*(ρ*X.s^3)) := by
  have hm := h2 x
  rw [length_side] at hm
  simp_rw [← box_eq (X:=X) hj] at hm
  have he := (h.one x).trans (ENNReal.ofReal_le_ofReal ht)
  have ho := occupancy hv.measurable hL hT (box_meas (X:=X) (parts n hj).1 x) hD hδ hμ hm he
  unfold bill
  rw [CountBound.gridMean_add hv.measurable hL hT measurable_const,
    constant hv hL hT _ _ _ ENNReal.ofReal_ne_top]
  refine le_trans (add_le_add le_rfl ho) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma Fair.bills (h : Fair X ρ T c C θ n hj) (hv : IsRepulsive X.v)
    (hL : 0 < X.L) (hT : 0 < T) (hD : 0 < D) (hδ : 0 < δ)
    (hμ : 0 < ρ*X.s^3) (ht : θ ≤ tolerance D δ) (h2 : Second X.v X.L T ρ D X.m n X.N J)
    (hn : ρ*X.L^3/2 ≤ n) :
    gridMean X.v X.L T X.m (fun w : Legs n J =>
      ∑ x, bill X ρ c C δ (firsts hj w) (seconds hj w) (ends hj w) x) ≤
        ENNReal.ofReal (4*δ*n) := by
  obtain ⟨ha,hb,hc⟩ := parts n hj
  rw [Environment.gridMean_sum hv.measurable hL hT _
    (F:=fun x w => bill X ρ c C δ (firsts hj w) (seconds hj w) (ends hj w) x)
    (bill_meas hv.measurable ρ c C δ ha hb hc)]
  refine le_trans (Finset.sum_le_sum fun x _ => h.budget hv hL hT hD hδ hμ ht h2 x) ?_
  have hcard : (Fintype.card (Cell X.N) : ℝ) = X.N ^ 3 := by simp [Cell,ZMod.card]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),hcard]
  apply ENNReal.ofReal_le_ofReal
  unfold Par.L at hn
  linarith only [mul_le_mul_of_nonneg_left hn hδ.le]

end Bulk.Glow
