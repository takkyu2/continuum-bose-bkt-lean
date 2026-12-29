module

public import Bulk.ShortagePeriodic
public import Bulk.AvenueRare
public import Bulk.MeterCompare

/-! # A measurable lift agreeing with every short displacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dial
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
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}


def wrap (L : ℝ) (x : Space) : Fin 3 → ℤ := fun i => ⌊(x i + L/2) / L⌋

def lift (L : ℝ) (x : Space) := x - period L (wrap L x)

@[fun_prop] lemma measurable_lift (L : ℝ) : Measurable (lift L) := by
  have hw : Measurable (wrap L) :=
    measurable_pi_iff.2 fun i => Int.measurable_floor.comp (by fun_prop)
  exact measurable_id.sub ((measurable_of_countable (period L)).comp hw)

lemma direct (hl : 0 < L) (x : Space) (u : Fin 3 → ℤ) (hu : ‖x + period L u‖ < L/2) :
    lift L x = x + period L u := by
  let e : Space := WithLp.toLp 2 fun _ : Fin 3 => L/2
  have he : x + e - period L (-u) ∈ cell L := by
    intro i
    have hh := (PiLp.norm_apply_le (x + period L u) i).trans_lt hu
    rw [Real.norm_eq_abs,abs_lt,PiLp.add_apply] at hh
    rw [period_neg,sub_neg_eq_add]
    change x i + L/2 + period L u i ∈ Set.Ico 0 L
    exact ⟨by linarith, by linarith⟩
  have hw : wrap L x = -u := (sub_period_mem_cell_iff hl _ _).mp he
  rw [lift,hw,period_neg,sub_neg_eq_add]

lemma norm_lift (hl : 0 < L) (hs : torusNorm L x < L/2) :
    ‖lift L x‖ = torusNorm L x := by
  obtain ⟨u,hu⟩ := Shortage.exists_torusNorm_eq hl x
  rw [direct hl _ u (by rwa [← hu]),hu]

lemma form (L : ℝ) (x : Space) : lift L x = x + period L (-wrap L x) := by
  rw [period_neg,← sub_eq_add_neg,lift]

end Bulk.Dial
