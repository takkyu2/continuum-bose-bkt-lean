module

public import Bulk.LockLimit
public import Bulk.LockProject

/-! # Transferring a uniform tube bound to exact, arbitrarily numerous observations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}
open Port
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

lemma regroup (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Paths n k → ℝ≥0∞} (hf : ∀ π, Measurable (F π))
    (ha : (k+1)*(j+1) = a+1) :
    obs L n k F (wrap L (meshMap hv hL ((1/T)/(k+1)) n j)) =
      Quay.sample hv hL T n a (fun π Y => F π (value (read (divide ha.symm Y)))) := by
  let D := fun π Y => F π (value (read (divide ha.symm Y)))
  have hd (π) : Measurable (D π) := (hf π).comp (by fun_prop)
  change _ = Quay.sample hv hL T n a D
  let h := ((1/T)/(k+1))/(j+1)
  have he : (1/T)/((a:ℝ)+1) = h := by
    unfold h
    rw [show (a:ℝ)+1 = (k+1:ℝ)*(j+1:ℝ) by exact_mod_cast ha.symm]
    field_simp
  unfold Quay.sample Anchor.grid
  rw [he]
  have hm (π) : Measurable (fun Y : Paths n a => D π Y * Harbor.full v L h (cutoff hv hL) π Y) :=
    (hd π).mul (Harbor.full_meas hv.measurable _ _ _ _ _)
  rw [lintegral_finsetSum _ (fun π _ => hm π)]
  exact congrArg (_ * ·) (sum_congr rfl fun π _ =>
    (observe hv.measurable hL (show 0 < h by unfold h;positivity) _ ha.symm π (hf π)).symm)

lemma normalized (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n k : ℕ) :
    obs L n k (fun _ _ => 1) (wrap L (lifted v L ((1/T)/(k+1)))) = Surf.Z v L T n := by
  have ht := obs_limit (n:=n) (k:=k) (F:=fun _ _ => 1) hv hL
    (show 0 < (1/T)/(k+1) by positivity) (fun _ => measurable_const) (fun _ _ => le_rfl)
  let a := fun j : ℕ => (k+1)*(j+1)-1
  have he (j) : (k+1)*(j+1) = a j+1 := by
    unfold a;exact (Nat.sub_add_cancel (by positivity : 0 < (k+1)*(j+1))).symm
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono
    (f:=id) (fun j => by change j ≤ a j;nlinarith [he j]) tendsto_id
  refine tendsto_nhds_unique ht (((Quay.unit hv hL hT n).comp ha).congr' ?_)
  exact .of_forall fun j =>
    (regroup (F:=fun _ _ => 1) hv hL hT (fun _ => measurable_const) (he j)).symm

lemma cap (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (q : ℕ) (k : ℕ)
    (hh : ∀ᶠ a in atTop, sample hv hL T n a (Port.loss L R b s x O q) ≤ K) :
    obs L n k (Port.loss L R b s x O q) (wrap L (lifted v L ((1/T)/(k+1)))) ≤ K := by
  let F := Port.loss (n:=n) (j:=k) L R b s x O q
  have hf (π) : Measurable (F π) := loss_meas L R b s x O q π
  have hu (π Y) : F π Y ≤ 1 := by unfold F Port.loss;split <;>simp
  refine le_of_tendsto (obs_limit hv hL (show 0 < (1/T)/(k+1) by positivity) hf hu) ?_
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show (k+1)*(j+1) ≠ 0 by positivity)
  have hja : j ≤ a := by nlinarith
  let D := fun π Y => F π (value (read (divide ha.symm Y)))
  refine le_trans (b:=sample hv hL T n a D) (regroup hv hL hT hf ha).le
    (le_trans ?_ (h₀ a (hj.trans hja)))
  exact mul_le_mul_right (lintegral_mono fun Y => sum_le_sum fun π _ =>
    mul_le_mul_left (coarse ha.symm Y L R b s x O q π) _) _

end Bulk.Lock
