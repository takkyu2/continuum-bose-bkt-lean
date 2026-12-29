module

public import Bulk.SmithGrid

/-! # Controlling the mass of simultaneous rejections by the empty term of the expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


variable [Fintype ι] [DecidableEq ι] {X₁ Y₁ : ι → Space}

lemma empty_weight {Ω : Type} [MeasurableSpace Ω] (V : Haven.Energy Ω)
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (G : SimpleGraph ι) (q : ℝ) :
    V.weight μ G q ∅ = ENNReal.ofReal ((1-q)^Fintype.card ι) := by
  have he : Expansion.inside G.edgeFinset (∅ : Finset ι) = ∅ := by
    refine eq_empty_of_forall_notMem fun e hn => ?_
    induction e with
    | _ i w => exact notMem_empty i ((Expansion.mem_inside.mp hn).2 i (Sym2.mem_mk_left i w))
  rw [Haven.Energy.weight,Haven.Energy.term,Expansion.expansionWeight_eq,he,powerset_empty,
    sum_singleton,Expansion.term_empty,card_empty,pow_zero,one_mul,mul_one,Nat.sub_zero]

lemma lower (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Kiln.Rows L h r s H b D (k+1) E V₁ V₂ X₁ Y₁) (l : ℕ) :
    ENNReal.ofReal (1/2) ^ Fintype.card ι * Kiln.product ha v L h r ε l E V₁ V₂ X₁ Y₁ ≤
      Kiln.rowmass ha v L h r ε l E V₁ V₂ X₁ Y₁ := by
  let μ := Kiln.laws ha v L h r ε l E V₁ V₂ X₁ Y₁
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => Kiln.prob F (e.pair i) l
  rw [(Kiln.expand F e l).1]
  refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_univ (∅ : Finset ι)))
  rw [Kiln.piece,mul_comm (ENNReal.ofReal (1/2) ^ _),empty_weight _ μ,
    ← ENNReal.ofReal_pow (by norm_num)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (by norm_num) (show 1/2 ≤ 1-q by linarith [F.halfq]) _)) _

lemma missed (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Kiln.Pair L h r s H b D (k+1) E V₁ V₂ x y) (l : ℕ) :
    Kiln.missed ha v L h r ε l E V₁ V₂ x y ≤
      ENNReal.ofReal ξ * Kiln.value ha v L h r ε l E V₁ V₂ x y := by
  refine le_trans (F.reject e l) (le_trans ?_ (mul_le_mul_right (F.half e l) _))
  rw [← mul_assoc,← ENNReal.ofReal_mul F.rare.le,mul_one_div]

lemma compare (F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Kiln.Rows L h r s H b D (k+1) E V₁ V₂ X₁ Y₁) (l : ℕ) :
    (∏ i, Kiln.missed ha v L h r ε l E V₁ V₂ (X₁ i) (Y₁ i)) ≤
      ENNReal.ofReal (2*ξ)^Fintype.card ι * Kiln.rowmass ha v L h r ε l E V₁ V₂ X₁ Y₁ := by
  refine le_trans (Finset.prod_le_prod fun i _ => missed F (e.pair i) l)
    (le_trans ?_ (mul_le_mul_right (lower F e l) _))
  rw [prod_mul_distrib,prod_const,card_univ,← mul_assoc,← mul_pow,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le F.rare.le),show 2*ξ*(1/2) = ξ by ring]
  exact le_rfl

end Bulk.Rejection
