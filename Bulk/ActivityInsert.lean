module

public import Bulk.ActivityEdges
public import Bulk.PrunePolynomial

/-! # Real signed mass with a bare activity at every site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

open Prune
variable (M : Net ι Ω) {f g : ι → Ω → ℝ} {i : ι} {U : Finset ι}

def Net.R (q : ℝ) (f : ι → Ω → ℝ) (U : Finset ι) := poly (fun _ => 1-q) (M.Z f) U

lemma Net.R_congr {q : ℝ} (he : ∀ i ∈ U, f i = g i) : M.R q f U = M.R q g U :=
  poly_congr (fun _ _ => rfl) (fun _ hs => M.congr fun j hj => he j (hs hj))

@[simp] lemma Net.R_empty (q : ℝ) (f : ι → Ω → ℝ) : M.R q f ∅ = 1 := by simp [Net.R]

lemma Net.insertion (q : ℝ) (hf : Test f) (hi : i ∉ U) :
    Integrable (fun x => f i x * M.R q (M.add f i x) U) (M.μ i) ∧
    M.R q f (insert i U) = (∫ x, f i x * M.R q (M.add f i x) U ∂M.μ i) -
      (1-q)*M.R q f U := by
  let p := fun D : Finset ι => ∏ _ ∈ D, -(1-q)
  have he : (fun x => f i x * M.R q (M.add f i x) U) = fun x =>
      ∑ D ∈ U.powerset, p D * (f i x * M.Z (M.add f i x) (U \ D)) := by
    funext x
    rw [R,poly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => mul_left_comm _ _ _
  have hh (D : Finset ι) := M.step (U := U \ D) hf (fun h => hi (Finset.mem_sdiff.mp h).1)
  have h1 (D : Finset ι) (_ : D ∈ U.powerset) := (hh D).1.const_mul (p D)
  rw [he]
  refine ⟨integrable_finsetSum _ h1,?_⟩
  rw [R,poly_insert _ _ hi,integral_finsetSum _ h1]
  refine congrArg (· - (1-q) * M.R q f U) (Finset.sum_congr rfl fun D _ => ?_)
  dsimp only
  rw [integral_const_mul,(hh D).2]

lemma Net.rec_site (q : ℝ) (hf : Test f) (hi : i ∈ U) :
    M.R q f U = (∫ x, f i x * M.R q (M.add f i x) (U.erase i) ∂M.μ i) -
      (1-q)*M.R q f (U.erase i) := by
  simpa only [Finset.insert_erase hi] using (M.insertion q hf (Finset.notMem_erase i U)).2

end Bulk.Activity
