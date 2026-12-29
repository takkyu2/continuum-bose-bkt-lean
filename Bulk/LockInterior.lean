module

public import Bulk.LockStep

/-! # Exact observation-time marginal after integration of the interior grid points -/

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
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

def cycle (B : Inlet.Map n) (π : Perm (Fin n)) (P : Table n k) :=
  ∏ u, B (P u) (after π P u)

lemma cycle_meas {B : Inlet.Map n} (hb : Measurable (Function.uncurry B)) (π : Perm (Fin n)) :
    Measurable (cycle (k:=k) B π) :=
  Finset.measurable_prod _ fun u _ => apply₂ hb (measurable_pi_apply u) (after_meas π u)

lemma inner (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l j : ℕ)
    (π : Perm (Fin n)) (P : Table n k) :
    (∫⁻ V : Fin (k+1) → Fin n → Vec Space j, chunk v L h l π (fun u => consPath (P u) (V u))
      ∂Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => box L) =
      cycle (wrap L (Half.steps v L h l j)) π P := by
  have hr (V : Fin (k+1) → Fin n → Vec Space j) :
      read (fun u => consPath (P u) (V u)) = P := by
    funext u i;simp [read,Harbor.head,consPath]
  let f (u : Fin (k+1)) (V : Fin n → Vec Space j) :=
    Harbor.gas v L h l (consPath (P u) V) (after π P u)
  have hm (u) : Measurable (f u) := gas_comp hv L h l
    (measurable_consPath_right (P u)) (measurable_const (a:=after π P u))
  unfold chunk
  simp_rw [hr]
  rw [lintegral_pi_pi (ν:=Measure.pi fun _ : Fin j => box L)]
  refine Eq.trans (Keel.array f hm) (prod_congr rfl fun u _ => ?_)
  exact fixed hv hL hh l j _ _

lemma observe (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (l : ℕ)
    (ha : a+1 = (k+1)*(j+1)) (π : Perm (Fin n))
    {F : Paths n k → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ Y : Paths n a, F (value (read (divide ha Y))) * Harbor.full v L h l π Y
      ∂Measure.pi fun _ => cellLegs L a) =
      ∫⁻ P : Table n k, F (value P) * cycle (wrap L (Half.steps v L h l j)) π P
        ∂Measure.pi fun _ => Measure.pi fun _ => box L := by
  have hm : Measurable (fun W : Row n k j => F (value (read W)) * chunk v L h l π W) :=
    ((hf.comp (value_meas n k)).comp (read_meas n k j)).mul (chunk_meas hv _ _ _ _)
  simp_rw [chunk_eq ha]
  rw [divide_int ha L hm,lintegral_pi_prod (cons_preserves L n j) hm]
  refine lintegral_congr fun P => ?_
  have hr (V : Fin (k+1) → Fin n → Vec Space j) :
      read (fun u => consPath (P u) (V u)) = P := by
    funext u i;simp [read,Harbor.head,consPath]
  simp_rw [hr]
  have hu : Measurable (fun V : Fin (k+1) → Fin n → Vec Space j =>
      chunk v L h l π (fun u => consPath (P u) (V u))) :=
    (chunk_meas hv _ _ _ _).comp (by unfold consPath;fun_prop)
  rw [lintegral_const_mul _ hu,inner hv hL hh]

end Bulk.Lock
