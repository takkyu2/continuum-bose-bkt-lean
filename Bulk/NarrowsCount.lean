module

public import Bulk.NarrowsHigh

/-! # Endpoint counts for the enlarged particle interval -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Narrows
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos Guard)
open Inshore (mesh gas mesh_time)
open Breakers (Z)
open Lagoon (turns)
open Marina (Band)
open Classical
variable {γ ξ χ ζ ω₀ d₀ : ℝ}

open AddOne (step)
open Shore (den)
open Channel (Scale dilute twice fine)
open Strait (left right charge paid)
variable {P W γ₀ σ χ₀ ξ₀ y w₀ : ℝ} {G : Model (Leg j)} {S : ℝ≥0∞} {t₀ : Scale M}

lemma clash {F U' : Strait.Root (Leg j)}
    (h : Strait.book G a (a+r) F ≤ Strait.book G a (a+r+r) U')
    (hV : 0 < V) (hV' : V ≠ ∞)
    (hf : ∀ n, a ≤ n → n ≤ a+r → 3*V ≤ part G n (charge F _))
    (hg : ∀ n, a ≤ n → n ≤ a+r+r → part G n (charge U' _) ≤ V) : False := by
  have hc : (∑ _ ∈ Icc a (a+r), 3*V) ≤ ∑ _ ∈ Icc a (a+r+r), V :=
    (sum_le_sum (fun i hi => hf i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)).trans
      (h.trans (sum_le_sum fun i hi => hg i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc] at hc
  have ht : ((Icc a (a+r+r)).card:ℝ≥0∞) < (Icc a (a+r)).card*3 := by
    exact_mod_cast (show (Icc a (a+r+r)).card < (Icc a (a+r)).card*3 by
      rw [Nat.card_Icc,Nat.card_Icc];omega)
  exact ((ENNReal.mul_lt_mul_iff_left hV.ne' hV').mpr ht).not_ge hc

lemma thesis (h : Strait.book G a (a+r) (left G q k H) ≤
    Strait.book G a (a+r+r) (right G q k H)) (hV : 0 < V) (hV' : V ≠ ∞)
    (hf : ∀ n, a ≤ n → n ≤ a+r → 3*ENNReal.ofReal factor*V ≤
      part G n (charge (left G q k H) _))
    (hg : S ≤ target P x k → ∀ n, a ≤ n → n ≤ a+r+r →
      part G n (charge (right G q k H) _) ≤ ENNReal.ofReal factor*V) :
    target P x k ≤ S := by
  by_contra! hs
  refine clash h (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr factor_pos).ne' hV.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV') ?_ (hg hs.le)
  intro n ha hb;rw [← mul_assoc];exact hf n ha hb

lemma finite {α : Type} {l : Filter α} {P : α → ℕ → Prop}
    (h : ∀ n, a ≤ n → n ≤ N → ∀ᶠ j in l, P j n) :
    ∀ᶠ j in l, ∀ n, a ≤ n → n ≤ N → P j n := by
  have hh : ∀ᶠ j in l, ∀ n ∈ Icc a N, P j n := by
    rw [Filter.eventually_all_finset]
    exact fun n hn => h n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  exact hh.mono fun _ hj n ha hb => hj n (mem_Icc.mpr ⟨ha,hb⟩)

end Bulk.Narrows
