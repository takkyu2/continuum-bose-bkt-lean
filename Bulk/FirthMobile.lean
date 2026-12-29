module

public import Bulk.FirthTurn

/-! # Mobile labels after shifting the origin of time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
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

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}


lemma mobile_meas (L R s : ℝ) (O : Fin m → Space) (π : Perm (Fin n)) (j : ℕ) :
    Measurable (fun Y : Paths n j => ((mobile L R s O 0 π Y).card:ℝ)) := by
  have h (i : Fin n) : MeasurableSet {Y : Paths n j | 0+1 < (orbit π i).card ∧
      Harbor.bad L R s O 0 π Y i (Sail.path π i (0+1))} := by
    rw [Set.ofPred_and]
    refine (MeasurableSet.const _).inter ?_
    exact Canal.fail_meas (f:=fun Y : Paths n j => fun u : Fin (0+1) =>
      Y (Sail.path π i u.val)) (g:=fun Y => Y (Sail.path π i (0+1)) 0) (by fun_prop)
      (by fun_prop) L R s O
  have he (Y : Paths n j) : ((mobile L R s O 0 π Y).card:ℝ) =
      ∑ i, if 0+1 < (orbit π i).card ∧
        Harbor.bad L R s O 0 π Y i (Sail.path π i (0+1)) then (1:ℝ) else 0 := by
    rw [← sum_filter];simp [mobile]
  simp_rw [he]
  exact measurable_fun_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

lemma many_meas (L R s x : ℝ) (O : Fin m → Space) (π : Perm (Fin n)) (j : ℕ) :
    Measurable (many L R s O 0 x π (j:=j)) :=
  Measurable.ite (measurableSet_le measurable_const (mobile_meas L R s O π j))
    measurable_const measurable_const

lemma mobile_le (hO : Separated L R O) (hR : 0 < R) (π : Perm (Fin n)) (Y : Paths n j) :
    ((mobile L R R O 0 π Y).card:ℝ) ≤ population L R O (Harbor.head Y) := by
  let S := mobile L R R O 0 π Y
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => Cane.field L R O (Harbor.head Y i))
    (subset_univ S) (fun _ _ _ => ENNReal.toReal_nonneg))
  have hi (i) (hi : i ∈ S) : 1 ≤ Cane.field L R O (Harbor.head Y i) := by
    have he : Mast.At L R O (Y i 0) := by
      simpa only [Fin.val_zero,Sail.zero] using (mem_filter.mp hi).2.2.1
    obtain ⟨p,hp⟩ := he
    exact Porch.on_site hO hR ⟨p,Cane.inside_mono hp (by linarith)⟩
  simpa [S] using sum_le_sum (s:=S) (fun i hi' => hi i hi')

lemma escape (hR : 0 < R) (π : Perm (Fin n)) (Y : Paths n j)
    (i : Fin n) (u : Fin (j+1)) (h : 1 < (orbit π i).card)
    {p : Fin m} (hi : Inside L R (O p) (Y i u))
    (hn : ¬ Inside L (2*R) (O p) (Y (π i) 0)) :
    i ∈ mobile L R R O 0 π (roll π Y u.val) := by
  rw [mobile,mem_filter]
  refine ⟨mem_univ _,h,?_⟩
  simp only [Harbor.bad,Canal.Fail,Canal.Escapes,Fin.val_zero,Sail.zero,exposed]
  have hd : R < torusNorm L (Y (π i) 0 - Y i u) := by
    have ht := Survive.torusNorm_add_le L (Y (π i) 0 - Y i u) (Y i u - O p)
    rw [sub_add_sub_cancel] at ht
    unfold Inside at *;linarith
  refine ⟨⟨p,Cane.inside_mono hi (by linarith)⟩,?_⟩
  by_cases hu : u.val = 0
  · right
    have hu' : u = 0 := Fin.ext hu
    subst u;simpa [roll,Sail.path] using hd
  left
  refine ⟨0,⟨j+1-u.val,by omega⟩,?_⟩
  rw [Fin.val_zero,Sail.zero,endpoint _ _ _ _ _ (by simp)]
  exact hd

end Bulk.Firth
