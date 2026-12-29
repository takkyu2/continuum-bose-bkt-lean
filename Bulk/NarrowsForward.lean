module

public import Bulk.NarrowsBand

/-! # Bounding both sides of a fixed finite particle window -/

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

open AddOne (room increment increment_pos)

lemma forward (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T)
    (hk : 1 ≤ k) (ht : y*r ≤ 3) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      ((n+1+(k+r):ℕ):ℝ) ≤ d*L^3 →
      1 ≤ step (den v L T) n → step (den v L T) n ≤ Real.exp y →
      ∀ m, n+1 ≤ m → m ≤ n+1+(k+r) →
      fac (-(slope v L T n*k)-4) * Surf.Z v L T (n+1) ≤ Surf.Z v L T m := by
  let s : ℝ := 1/((k+r:ℕ):ℝ)
  have hs : 0 < s := by unfold s;positivity
  have hc := increment_pos v hd hT
  obtain ⟨L₀,h₀,hr⟩ := room hd one_pos hc (half_pos hs) (k+r)
  filter_upwards [eventually_ge_atTop L₀,eventually_ge_atTop (√(1/T))] with L hl hu n hn hx hy m hm hm'
  let x := slope v L T n
  have hL := h₀.trans hl
  have hL' := one_pos.trans_le hL
  have hx' : 0 ≤ x := Real.log_nonneg hx
  have hxy : x ≤ y := log_le hv hL' hT hy
  have hz : ∀ i, 0 < den v L T i := Tag.partition_pos hv hL' hT
  have hslow : AddOne.slow (den v L T) (increment v d T / L^3) m :=
    AddOne.small hv hd hT (max_le hL hu) ((Nat.cast_le.mpr hm').trans hn)
  have hz' : step (den v L T) n = Real.exp x :=
    (Real.exp_log (lt_of_lt_of_le one_pos hx)).symm
  have ex : step (den v L T) n + ((m-(n+1):ℕ):ℝ)*(increment v d T / L^3) < Real.exp (x+s) := by
    rw [Real.exp_add,← hz']
    have h := (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (show m-(n+1) ≤ k+r by omega))
        (show 0 ≤ increment v d T / L^3 by positivity)).trans (hr L hl).2
    nlinarith [Real.add_one_le_exp s]
  have ho : n+(m-(n+1))+1 = m := by omega
  have hs' : AddOne.slow (den v L T) (increment v d T / L^3) (n+(m-(n+1))+1) := by
    rwa [ho]
  have hb := Cove.prefix_ratios hz hs' (by positivity) (add_nonneg hx' hs.le) ex
    (le_refl (n+1)) (by omega)
  rw [ho] at hb
  have ha : (x+s)*((m-(n+1):ℕ):ℝ) ≤ x*k+4 := by
    refine (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show m-(n+1) ≤ k+r by omega)) (add_nonneg hx' hs.le)).trans ?_
    unfold s
    rw [add_mul,one_div,inv_mul_cancel₀ (by positivity),Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg r (α:=ℝ))]
  rw [fac,Surf.Z,Surf.Z,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (show Real.exp (-(x*k)-4)*den v L T (n+1) ≤ den v L T m from ?_)
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_of_le_one_left (hz _).le (Real.exp_le_one_iff.mpr (by linarith only [ha]))

lemma descending (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (h : N ≤ m)
    (h₀ : ∀ n, N ≤ n → n+1 ≤ m → 1 ≤ step (den v L T) n) :
    Surf.Z v L T m ≤ Surf.Z v L T N := by
  have hz : ∀ i, 0 < den v L T i := Tag.partition_pos hv hL hT
  refine ENNReal.ofReal_le_ofReal (show den v L T m ≤ den v L T N from ?_)
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact ((one_le_div (hz _)).mp (h₀ n hn le_rfl)).trans
      (ih (fun i hi hi' => h₀ i hi (by omega)))

end Bulk.Narrows
