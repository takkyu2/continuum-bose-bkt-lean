module

public import Bulk.TurnCompare
public import Bulk.ArmsCut
public import Bulk.TagTransfer
import BoseGas2D.Gas.LoopGasSplit

/-! # Relabelling the uncut part of a period at fixed winding sum -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


abbrev Place (n : ℕ) := Fin n → Space
abbrev Images (n : ℕ) := Fin n → Fin 3 → ℤ

def chain (X : Par) (j : ℕ) (T : ℝ) (J : ℕ) (π : Perm (Fin n))
    (A B : Place n) : ℝ≥0∞ :=
  ∑' u : Images n, armsKernel X.v X.L T X.m J (J+1-2*(j+1)) B (move X.L ⟨π,u⟩ A)

lemma measurable_chain (hv : Measurable X.v) (j : ℕ) (T : ℝ) (J : ℕ) (π : Perm (Fin n)) :
    Measurable fun u : Place n × Place n => chain X j T J π u.1 u.2 :=
  Measurable.tsum fun a =>
    (measurable_ofReal_gridKernel (Unfold.measurable_energy hv X.L X.m) _ _).comp
      (measurable_snd.prodMk ((measurable_move X.L (⟨π,a⟩ : Move n)).comp measurable_fst))

lemma chain_comp (hv : Measurable X.v) (hT : 0 < T) (j J : ℕ) (π : Perm (Fin n))
    (A B : Place n) :
    chain X j T J π A (B ∘ π) = chain X j T J 1 A B := by
  let e : Perm (Images n) :=
    ⟨(· ∘ π),(· ∘ π.symm),by intro u;ext i; simp,by intro u;ext i;simp⟩
  have hh : 0 < 1/T/((J:ℝ)+1) := by positivity
  let g : Move n := ⟨π,0⟩
  have h1 : B ∘ π = move X.L g B := by ext i; simp [Cut.move,g,Unfold.period_zero]
  have h2 (u : Images n) : move X.L (⟨π,e u⟩ : Move n) A =
      move X.L g (move X.L (⟨1,u⟩ : Move n) A) := by
    ext i; simp [Cut.move,g,e,Unfold.period_zero]
  refine Eq.trans (e.tsum_eq fun u => armsKernel X.v X.L T X.m J (J+1-2*(j+1))
    (B ∘ π) (move X.L (⟨π,u⟩ : Move n) A)).symm ?_
  refine tsum_congr fun u => ?_
  rw [h1,h2]
  exact gridKernel_move hv X.L hh X.m g _ _ _

variable [NeZero X.N] {W : Mix n j}

def trace (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ) : ProfileSum n X.N :=
  fun π V => ∫⁻ A, ∫⁻ B, chain X j T J π A B * cutFlags X W A B V ∂volume ∂cellVol X.L n

lemma trace_eq (hv : Measurable X.v) (hT : 0 < T) (W : Mix n j) (J : ℕ)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) :
    trace X W T J π V =
      ∫⁻ A, ∫⁻ B, chain X j T J 1 A B * cutFlags X W A (B ∘ π) V ∂volume ∂cellVol X.L n := by
  refine lintegral_congr fun A => ?_
  have ht := BoseGas2D.Gas.lintegral_comp_relabel (ν := (volume : Measure Space)) π
    (fun B => chain X j T J π A B * cutFlags X W A B V)
  simp_rw [chain_comp hv hT] at ht
  exact ht.symm

end Bulk.Turn
