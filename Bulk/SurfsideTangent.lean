module

public import Bulk.SurfsideFrame

/-! # Conditional tangent estimate for a marked bridge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surfside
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)

def damage (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (F : Leg j → ℝ≥0∞) (Y : Paths n j) :=
  bridge L h (Y i 0) (Y (π i) 0) (fun P => F P * ENNReal.ofReal (exposure v L h l i Y P))

lemma tangent (hv : Measurable v) (hh : 0 < h) (L : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (Y : Paths n j) {G : Leg j → ℝ≥0∞} (hg : Measurable G)
    (hF : ∀ P, F (update Y i P) = G P) (M : ℝ) :
    ENNReal.ofReal (1+M+1) * bridge L h (Y i 0) (Y (π i) 0) G ≤
      fac (1+M) * pay v L h l π i F Y + damage v L h l π i G Y := by
  have hm : Measurable fun P => LoopBounds.arc L h h (Y (π i) 0) P *
      (fac (-exposure v L h l i Y P) * G P) :=
    (arc_meas _ _ _ _).mul ((fac_meas.comp
      (exposure_meas hv measurable_const measurable_id L h l i).neg).mul hg)
  simp only [damage,Inshore.pay,hF,bridge]
  erw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (fac_fin _),← lintegral_add_left (measurable_const.mul hm)]
  refine lintegral_mono fun P => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm (ENNReal.ofReal _)]
  refine (mul_le_mul_right (Cabin.tangent M (exposure_nn v L hh l i Y P)) _).trans_eq ?_
  ring

lemma normalize (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h)
    (l : ℕ) (π : Perm (Fin n)) (i : Fin n) (F : Paths n j → ℝ≥0∞) (Y : Paths n j) :
    expect v L h l π i F Y * pay v L h l π i (fun _ => 1) Y = pay v L h l π i F Y :=
  ENNReal.div_mul_cancel (pay_pos v hL hh l π i Y).ne'
    (ne_top_of_le_ne_top (pheat_ne_top hL (duration_pos hh j) _) (pay_le v hL hh l π i Y))

lemma damage_all (hv : Measurable v) (hh : 0 < h) (L : ℝ) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) {G : Leg j → ℝ≥0∞} (hg : Measurable G) :
    damage v L h l π i G Y ≤ ∑ a, bridge L h (Y i 0) (Y (π i) 0)
        (fun P => G P * ENNReal.ofReal (legEnergy v L h l P (Y a))) := by
  have he (P : Leg j) := ENNReal.ofReal_sum_of_nonneg (s:=univ.erase i)
    (f:=fun a => legEnergy v L h l P (Y a)) (fun _ _ => legEnergy_nonneg v L hh.le l _ _)
  simp_rw [damage,exposure,he,mul_sum]
  have hm (a : Fin n) : Measurable fun P => G P * ENNReal.ofReal (legEnergy v L h l P (Y a)) :=
    hg.mul (energy_meas hv _ _ _ _)
  rw [bridge_sum _ hm]
  exact sum_le_sum_of_subset (erase_subset _ _)

def mark (ha : a+1 = 2*(j+1)) (v : Space → ℝ≥0∞) (L : ℝ) (l : ℕ) (i w : Fin n)
    (Y : Paths n a) :=
  potential v L l (Y i (pivot ha)) (Y w (pivot ha))

lemma mark_meas (ha : a+1 = 2*(j+1)) (hv : Measurable v) (L : ℝ) (l : ℕ) (i w : Fin n) :
    Measurable (mark ha v L l i w) := by
  unfold mark
  exact Anchor.apply₂ (potential_meas hv L l) (by fun_prop) (by fun_prop)

lemma marked (ha : a+1 = 2*(j+1)) (f : Frame v C R L h d b δ j)
    (π : Perm (Fin n)) {i w : Fin n} (hw : w ≠ i) (Y : Paths n a)
    (hr : Within L R H (duration h j) (Y i 0) (Y w (pivot ha)) (Y (π i) 0)) (M : ℝ) :
    let l := Kernel.cutoff f.good f.box
    ENNReal.ofReal (1+M+1) * ENNReal.ofReal (credit v H * crest (duration h j)^2) ≤
      fac (1+M) * (expect v L h l π i (mark ha v L l i w) Y * ENNReal.ofReal (crest (duration h j))) +
        damage v L h l π i (observe ha v L l (Y w (pivot ha))) Y := by
  intro l
  have hm : Measurable (observe ha v L l (Y w (pivot ha))) :=
    probe_meas f.good.measurable _ _ _ _
  have he (P : Leg a) : mark ha v L l i w (update Y i P) = observe ha v L l (Y w (pivot ha)) P := by
    rw [mark,Function.update_self,Function.update_of_ne hw];rfl
  have ht := duration_pos f.step j
  refine (mul_le_mul_right (near_contact ha f.good f.box f.major f.step hr) _).trans
    ((tangent f.good.measurable f.step L l π i Y hm he M).trans (add_le_add ?_ le_rfl))
  rw [← normalize v f.box f.step l π i _ Y]
  exact mul_le_mul_right (mul_le_mul_right ((pay_le v f.box f.step l π i Y).trans
    (cap f.size ht (by rw [span ha];linarith) _ _)) _) _

end Bulk.Surfside
