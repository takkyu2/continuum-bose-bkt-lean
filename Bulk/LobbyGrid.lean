module

public import Bulk.FoyerLate
public import Bulk.SurfLower

/-! # A kernel with one terminal coordinate replaced before permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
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
variable {π : Perm (Fin n)} {i : Fin n} {A₀ : Vec Space n → Vec Space n → ℝ≥0∞}


def replace (π : Perm (Fin n)) (i : Fin n) (P : Vec Space n) (z : Space) :=
  Function.update P i z ∘ π

lemma repl_meas {Ω : Type} [MeasurableSpace Ω] (π : Perm (Fin n)) (i : Fin n)
    {F : Ω → Vec Space n} {G : Ω → Space} (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun x => replace π i (F x) (G x)) := by
  refine measurable_pi_iff.mpr fun w => ?_
  by_cases hw : π w = i
  · simp only [replace,Function.comp_apply,hw,Function.update_self];exact hg
  simp only [replace,Function.comp_apply,Function.update_of_ne hw]
  exact (measurable_pi_apply (π w)).comp hf

lemma same (π : Perm (Fin n)) (P : Paths n j) (i : Fin n) (z : Space) :
    Portal.targets π P (π.symm i) z = replace π i (Harbor.head P) z := by
  funext w
  by_cases hw : π w = i
  · simp only [Portal.targets,← hw,Equiv.symm_apply_apply,Function.update_self,replace,
      Function.comp_apply]
  have hn : w ≠ π.symm i := fun hh => hw (π.eq_symm_apply.mp hh)
  simp only [Portal.targets,replace,Function.comp_apply,Function.update_of_ne hw,
    Function.update_of_ne hn]
  rfl

def arm (L : ℝ) (π : Perm (Fin n)) (i : Fin n) (A₀ : Vec Space n → Vec Space n → ℝ≥0∞) :=
  ∫⁻ P, ∫⁻ z, A₀ P (replace π i P z) ∂Half.box L ∂Measure.pi fun _ => Half.box L

def cut (L : ℝ) (n : ℕ) (A₀ : Vec Space n → Vec Space n → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∑ i, arm L π i A₀

lemma arm_meas (π : Perm (Fin n)) (i : Fin n) (ha : Measurable (Function.uncurry A₀)) :
    Measurable (fun u : Vec Space n × Space => A₀ u.1 (replace π i u.1 u.2)) :=
  Anchor.apply₂ ha measurable_fst (repl_meas π i measurable_fst measurable_snd)

lemma grid (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n j : ℕ) :
    Foyer.opened v L (Porch.tick T j) (cutoff hv hL) n j =
      cut L n (wrap L (meshMap hv hL (1/T) n j)) := by
  let h := Porch.tick T j
  let l := cutoff hv hL
  let A₀ := wrap L (meshMap hv hL (1/T) n j)
  have hh := Porch.tick_pos hT j
  have hm := wrap_meas (mesh_meas hv hL (1/T) n j) L
  unfold Foyer.opened Side.sumAll cut
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  rw [lintegral_finsetSum _ (fun i _ => Portal.broken_meas hv.measurable _ _ _ π i),
    ← Equiv.sum_comp π.symm]
  refine sum_congr rfl fun i _ => ?_
  have hb : Measurable (fun u : Paths n j × Space =>
      Portal.gap v L h l π u.1 (π.symm i) u.2) :=
    Portal.gap_meas hv.measurable L h l π _ measurable_fst measurable_snd
  unfold Portal.broken arm
  refine (lintegral_lintegral_swap hb.aemeasurable).trans (Eq.trans ?_
    (lintegral_lintegral_swap (arm_meas π i hm).aemeasurable).symm)
  refine lintegral_congr fun z => ?_
  simp only [Portal.gap,same]
  have hi := Anchor.cross hv.measurable hL hh l j (F:=fun _ => 1)
    (G:=fun P => replace π i P z) measurable_const (repl_meas π i measurable_id measurable_const)
  simp only [one_mul] at hi
  exact hi

end Bulk.Lobby
