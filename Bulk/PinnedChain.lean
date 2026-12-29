module

public import Bulk.TurnReturn
import BoseGas2D.Gas.LoopGasSplit

/-! # Restrict the uncut kernel to any event of the three winding coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

abbrev Event := Set (Fin 3 → ℤ)

def keep (D : Event) (u : Images n) : ℝ≥0∞ :=
  if (∑ i, u i) ∈ D then 1 else 0

def pchain (D : Event) (X : Par) (j : ℕ) (T : ℝ) (J : ℕ) (π : Perm (Fin n))
    (A B : Place n) : ℝ≥0∞ :=
  ∑' u : Images n, keep D u * armsKernel X.v X.L T X.m J (J+1-2*(j+1)) B (move X.L ⟨π,u⟩ A)

variable {D : Event}

lemma measurable_pchain (hv : Measurable X.v) (j : ℕ) (T : ℝ) (J : ℕ) (π : Perm (Fin n)) :
    Measurable fun u : Place n × Place n => pchain D X j T J π u.1 u.2 :=
  Measurable.tsum fun a =>
    measurable_const.mul ((measurable_ofReal_gridKernel (Unfold.measurable_energy hv X.L X.m) _ _).comp
      (measurable_snd.prodMk ((measurable_move X.L (⟨π,a⟩ : Move n)).comp measurable_fst)))

lemma pchain_comp (hv : Measurable X.v) (hT : 0 < T) (j J : ℕ) (π : Perm (Fin n))
    (A B : Place n) :
    pchain D X j T J π A (B ∘ π) = pchain D X j T J 1 A B := by
  let e : Perm (Images n) :=
    ⟨(· ∘ π),(· ∘ π.symm),by intro u;ext i; simp,by intro u;ext i;simp⟩
  have hh : 0 < 1/T/((J:ℝ)+1) := by positivity
  let g : Move n := ⟨π,0⟩
  have h1 : B ∘ π = move X.L g B := by ext i; simp [Cut.move,g,Unfold.period_zero]
  have h2 (u : Images n) : move X.L (⟨π,e u⟩ : Move n) A =
      move X.L g (move X.L (⟨1,u⟩ : Move n) A) := by
    ext i; simp [Cut.move,g,e,Unfold.period_zero]
  refine Eq.trans (e.tsum_eq fun u => keep D u * armsKernel X.v X.L T X.m J (J+1-2*(j+1))
    (B ∘ π) (move X.L (⟨π,u⟩ : Move n) A)).symm ?_
  refine tsum_congr fun u => ?_
  have he : keep D (e u) = keep D u := by
    unfold keep
    rw [show (∑ i, (e u) i) = ∑ i, u i from Equiv.sum_comp π u]
  rw [h1,h2,he]
  exact congrArg (keep D u * ·) (gridKernel_move hv X.L hh X.m g _ _ _)

variable [NeZero X.N] {W : Mix n j}

def ptrace (D : Event) (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ) : ProfileSum n X.N :=
  fun π V => ∫⁻ A, ∫⁻ B, pchain D X j T J π A B * cutFlags X W A B V ∂volume ∂cellVol X.L n

lemma ptrace_eq (hv : Measurable X.v) (hT : 0 < T) (W : Mix n j) (J : ℕ)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) :
    ptrace D X W T J π V =
      ∫⁻ A, ∫⁻ B, pchain D X j T J 1 A B * cutFlags X W A (B ∘ π) V ∂volume ∂cellVol X.L n := by
  refine lintegral_congr fun A => ?_
  have ht := BoseGas2D.Gas.lintegral_comp_relabel (ν := (volume : Measure Space)) π
    (fun B => pchain D X j T J π A B * cutFlags X W A B V)
  simp_rw [pchain_comp hv hT] at ht
  exact ht.symm


lemma ptrace_le (D : Event) (X : Par) [NeZero X.N] (W : Mix n j) (T : ℝ) (J : ℕ)
    (π : Perm (Fin n)) (V : Finset (Vertex X.N)) :
    ptrace D X W T J π V ≤ Turn.trace X W T J π V := by
  refine lintegral_mono fun A => lintegral_mono fun B => mul_le_mul_left ?_ _
  exact tsum_le_tsum fun u => by unfold keep; split <;> simp

end Bulk.Pinned
