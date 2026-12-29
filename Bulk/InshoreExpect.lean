module

public import Bulk.InshoreFreeze

/-! # A conditional expectation with respect to one interacting leg -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inshore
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

def pay (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (F : Paths n j → ℝ≥0∞) (Y : Paths n j) :=
  bridge L h (Y i 0) (Y (π i) 0) (fun P => fac (-exposure v L h l i Y P) * F (update Y i P))

def expect (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (F : Paths n j → ℝ≥0∞) (Y : Paths n j) :=
  pay v L h l π i F Y / pay v L h l π i (fun _ => 1) Y

lemma arc_meas (L h : ℝ) (z : Space) (j : ℕ) :
    Measurable (fun P : Leg j => LoopBounds.arc L h h z P) :=
  measurable_arc L h h measurable_const measurable_id

lemma pin_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → Leg j → ℝ≥0∞}
    {x : Ω → Space} (hm : Measurable (Function.uncurry f)) (hx : Measurable x) (L : ℝ) :
    Measurable fun Y => ∫⁻ P, f Y P ∂pinned (x Y) L j := by
  have he (Y : Ω) : (∫⁻ P, f Y P ∂pinned (x Y) L j) =
      ∫⁻ W : Fin j → Space, f Y (Fin.cons (x Y) W)
        ∂Measure.pi fun _ => box L :=
    Canal.start _ _ (show Measurable (f Y) from hm.comp measurable_prodMk_left)
  have h₁ : Measurable fun z : Ω × (Fin j → Space) =>
      (Fin.cons (x z.1) z.2 : Leg j) := by
    refine Measurable.of_eval fun u => ?_
    cases u using Fin.cases
    · simp only [Fin.cons_zero];exact hx.comp measurable_fst
    · simp only [Fin.cons_succ];exact (measurable_pi_apply _).comp measurable_snd
  simp_rw [he]
  have hc : Measurable fun z : Ω × (Fin j → Space) => f z.1 (Fin.cons (x z.1) z.2) :=
    hm.comp (f:=fun z : Ω × (Fin j → Space) => (z.1,(Fin.cons (x z.1) z.2 : Leg j))) (measurable_fst.prodMk h₁)
  exact hc.lintegral_prod_right'

lemma pay_joint (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (hF : Measurable F) :
    Measurable fun z : Paths n j × Leg j => LoopBounds.arc L h h (z.1 (π i) 0) z.2 *
      (fac (-exposure v L h l i z.1 z.2) * F (update z.1 i z.2)) := by
    have h₁ : Measurable fun z : Paths n j × Leg j => z.1 (π i) 0 := by fun_prop
    have h₂ := measurable_arc L h h h₁ (measurable_snd (α:=Paths n j) (β:=Leg j))
    have h₃ := exposure_meas (n:=n) (j:=j) (Ω:=Paths n j × Leg j)
      hv measurable_fst measurable_snd L h l i
    have h₄ := update_meas (n:=n) (S:=Leg j) (Ω:=Paths n j × Leg j)
      measurable_fst measurable_snd i
    exact h₂.mul ((fac_meas.comp h₃.neg).mul (hF.comp h₄))

lemma pay_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (hF : Measurable F) : Measurable (pay v L h l π i F) := by
  unfold pay bridge
  exact pin_meas (f:=fun Y P => LoopBounds.arc L h h (Y (π i) 0) P *
    (fac (-exposure v L h l i Y P) * F (update Y i P))) (x:=fun Y => Y i 0)
    (pay_joint hv L h l π i hF) (by fun_prop) L

lemma expect_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (hF : Measurable F) : Measurable (expect v L h l π i F) :=
  (pay_meas hv L h l π i hF).div (pay_meas hv L h l π i measurable_const)

lemma pay_update (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (F : Paths n j → ℝ≥0∞) (Y : Paths n j) (hp : P 0 = Y i 0) :
    pay v L h l π i F (update Y i P) = pay v L h l π i F Y := by
  simp only [pay,first_update Y i _ hp,exposure_update,Function.update_idem]

lemma expect_update (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (i : Fin n)
    (F : Paths n j → ℝ≥0∞) (Y : Paths n j) (hp : P 0 = Y i 0) :
    expect v L h l π i F (update Y i P) = expect v L h l π i F Y := by
  rw [expect,expect,pay_update v L h l π i F Y hp,pay_update v L h l π i (fun _ => 1) Y hp]

lemma pay_le (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) :
    pay v L h l π i (fun _ => 1) Y ≤ hop L (duration h j) (Y i 0) (Y (π i) 0) := by
  rw [duration,← Canal.mass hL hh (Y i 0) (Y (π i) 0) j]
  refine lintegral_mono fun P => mul_le_mul_right ?_ _
  dsimp only
  rw [mul_one,← fac_zero,fac_le]
  exact neg_nonpos.mpr (exposure_nn _ _ hh _ _ _ _)

lemma hop_pos (L : ℝ) (ht : 0 < t) (x y : Space) : 0 < hop L t x y := by
  refine lt_of_lt_of_le (b:=ENNReal.ofReal (heat t (y-x + period L 0))) ?_ (le_tsum (fun a => ENNReal.ofReal (heat t (y-x + period L a))) 0)
  apply ENNReal.ofReal_pos.mpr
  unfold heat
  positivity

lemma pay_pos (v : Space → ℝ≥0∞) (hL : 0 < L) (hh : 0 < h) (l : ℕ) (π : Perm (Fin n))
    (i : Fin n) (Y : Paths n j) : 0 < pay v L h l π i (fun _ => 1) Y := by
  let c := (univ.erase i).card * (h * ((j+1:ℕ)*l))
  have hx (P : Leg j) : exposure v L h l i Y P ≤ c := by
    refine (sum_le_sum (g:=fun _ => h*((j+1:ℕ)*l)) fun a _ =>
      mul_le_mul_of_nonneg_left ?_ hh.le).trans_eq ?_
    · refine (sum_le_sum (g:=fun _ => (l:ℝ)) (fun u _ => ?_)).trans_eq (by simp)
      exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top l) (min_le_right _ _)).trans_eq (by simp)
    simp [c]
  refine lt_of_lt_of_le (ENNReal.mul_pos (hop_pos L (duration_pos hh j) (Y i 0) (Y (π i) 0)).ne' (fac_pos (-c)).ne') ?_
  rw [duration,← Canal.mass hL hh (Y i 0) (Y (π i) 0) j,bridge,
    ← lintegral_mul_const' _ _ (fac_fin _)]
  refine lintegral_mono fun P => ?_
  simp only [mul_one]
  exact mul_le_mul_right (fac_le.mpr (neg_le_neg (hx P))) _

end Bulk.Inshore
