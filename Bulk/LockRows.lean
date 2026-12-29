module

public import Bulk.QuayGrid

/-! # Regrouping by observation time, with a common conditioning position per particle -/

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

abbrev Row (n k j : ℕ) := Fin (k+1) → Paths n j
abbrev Table (n k : ℕ) := Fin (k+1) → Vec Space n

def divide (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a) : Row n k j :=
  fun u i => blocks ha (Y i) u

def read (W : Row n k j) : Table n k := fun u => Harbor.head (W u)

def value (P : Table n k) : Paths n k := fun i u => P u i

@[fun_prop] lemma divide_meas (ha : a+1 = (k+1)*(j+1)) :
    Measurable (divide (n:=n) ha) := by unfold divide blocks;fun_prop

@[fun_prop] lemma read_meas (n k j : ℕ) : Measurable (read (n:=n) (k:=k) (j:=j)) := by
  unfold read;fun_prop

@[fun_prop] lemma value_meas (n k : ℕ) : Measurable (value (n:=n) (k:=k)) := by
  unfold value;fun_prop

lemma divide_int (ha : a+1 = (k+1)*(j+1)) (L : ℝ)
    {F : Row n k j → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ Y : Paths n a, F (divide ha Y) ∂Measure.pi fun _ => cellLegs L a) =
      ∫⁻ W, F W ∂Measure.pi fun _ => Measure.pi fun _ => cellLegs L j := by
  have hp := measurePreserving_pi (fun _ : Fin n => cellLegs L a)
    (fun _ => Measure.pi fun _ => cellLegs L j) (fun _ => blocks_preserve ha L)
  let G := fun X : Canal.Matrix n (k+1) j => F (fun u i => X i u)
  have hg : Measurable G := hf.comp (f:=fun X : Canal.Matrix n (k+1) j => fun u i => X i u) (by fun_prop)
  refine Eq.trans (hp.lintegral_comp hg) ?_
  rw [lintegral_pi_pi (ν:=cellLegs L j) G,lintegral_pi_pi (ν:=cellLegs L j) F,
    ← lintegral_comp_relabel (Equiv.prodComm (Fin n) (Fin (k+1)))]
  rfl

lemma cons_preserves (L : ℝ) (n j : ℕ) :
    MeasurePreserving (fun z : Vec Space n × (Fin n → Vec Space j) => consPath z.1 z.2)
      ((Measure.pi fun _ => box L).prod (Measure.pi fun _ => Measure.pi fun _ => box L))
      (Measure.pi fun _ => cellLegs L j) := by
  have h₁ := measurePreserving_pi (fun _ : Fin n => (box L).prod (Measure.pi fun _ => box L))
    (fun _ => cellLegs L j) (fun _ => measurePreserving_cons (fun _ : Fin (j+1) => box L))
  have h₂ := (measurePreserving_arrowProdEquivProdArrow Space (Vec Space j) (Fin n)
    (fun _ => box L) (fun _ => Measure.pi fun _ => box L)).symm
  exact h₁.comp h₂

end Bulk.Lock
