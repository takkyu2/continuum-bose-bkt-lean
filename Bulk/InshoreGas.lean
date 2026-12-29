module

public import Bulk.LittoralReverse
public import Bulk.QuayControl
public import Bulk.CycleMark

/-! # The interacting periodic time mesh as a cycle model -/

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


def gas (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (j : ℕ) : Model (Leg j) where
  μ := cellLegs L j
  sigma := by unfold cellLegs;infer_instance
  M := blockKernel (hop L h)
  E := legEnergy v L h (Kernel.cutoff hv hL)
  links := measurable_blockKernel _ _
  pair := measurable_legEnergy hv.measurable _ _ _ _
  pos := legEnergy_nonneg v L hh.le _
  symm := legEnergy_comm _ _ _ _

def mesh (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (j : ℕ) :=
  gas hv hL (div_pos (one_div_pos.mpr hT) (show 0 < (j:ℝ)+1 by positivity)) j

lemma sample (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) :
    part (mesh hv hL hT j) n F = Quay.sample hv hL T n j F := by
  erw [Quay.sample,Anchor.grid,part,lintegral_finsetSum _ (fun π _ =>
    (hf π).mul (Harbor.full_meas hv.measurable _ _ _ _ _))]
  exact congrArg (_ * ·) (sum_congr rfl fun π _ => lintegral_congr fun X => mul_comm _ _)

lemma unit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => part (mesh hv hL hT j) n (fun _ _ => 1)) atTop (𝓝 (Surf.Z v L T n)) := by
  simp_rw [sample hv hL hT (F:=fun _ _ => 1) (fun _ => measurable_const)]
  exact Quay.unit hv hL hT n

lemma payment (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (i : ℕ)
    (a : Fin (i+1)) (P : Leg j) :
    let G := gas hv hL hh j
    (∫⁻ Z, links G.M (finRotate (i+1)) Z * ENNReal.ofReal (G.E (Z a) P)
       ∂Measure.pi fun _ => G.μ) ≤
      pheat L ((i+1:ℕ)*(j*h+h)) 0 * ENNReal.ofReal ((j*h+h)*strength v) := by
  have hm := cycle_average hv hL hh (Kernel.cutoff hv hL) (Nat.succ_pos i) a P
  rw [cycle_mass hL hh (Nat.succ_pos i)] at hm
  refine hm.trans_eq ?_
  rw [mul_comm (ENNReal.ofReal (L^3)),mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

omit [DecidableEq ι] in
lemma loop_test {S' : Type} [MeasurableSpace S'] (G : Model S') (i : ℕ) (X : ι → S')
    (ha : ∀ (a : Fin (i+1)) (P : S'),
      (∫⁻ Z, links G.M (finRotate (i+1)) Z * ENNReal.ofReal (G.E (Z a) P)
        ∂Measure.pi fun _ => G.μ) ≤ V) :
    cost G (field G X) 0 i ≤ Fintype.card ι * V := by
  let P := links G.M (finRotate (i+1))
  have hP := measurable_links G.links (finRotate (i+1))
  have hm (a : Fin (i+1)) (b : ι) :
      Measurable fun Z : Fin (i+1) → S' => P Z * ENNReal.ofReal (G.E (Z a) (X b)) :=
    hP.mul ((G.pair.comp (f:=fun Z : Fin (i+1) → S' => (Z a,X b))
      ((measurable_pi_apply a).prodMk measurable_const)).ennreal_ofReal)
  have hl (Z : Fin (i+1) → S') :
      loop G i Z * hit (field G X) Z * fac (-amt 0 Z) ≤
        ((i+1:ℕ):ℝ≥0∞)⁻¹ * (∑ a, ∑ b, P Z * ENNReal.ofReal (G.E (Z a) (X b))) := by
    have hu : Shore.dens G.M G.E (finRotate (i+1)) Z ≤ P Z :=
      mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pairSum_nonneg G.pos _))))
    rw [show amt (0:S' → ℝ) Z = 0 by simp [amt],neg_zero,fac_zero,mul_one,loop]
    refine (mul_le_mul' (mul_le_mul_right hu _) (hit_amt _ _)).trans_eq ?_
    rw [amt,ENNReal.ofReal_sum_of_nonneg (fun _ _ => field_nn _ _ _),mul_assoc,mul_sum]
    refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
    rw [field,ENNReal.ofReal_sum_of_nonneg (fun _ _ => G.pos _ _),mul_sum]
  refine (lintegral_mono hl).trans ?_
  erw [lintegral_const_mul _ (measurable_fun_sum _ fun a _ => measurable_fun_sum _ (fun b _ => hm a b)),
    lintegral_finsetSum _ (fun a _ => measurable_fun_sum _ fun b _ => hm a b)]
  have he (a : Fin (i+1)) := lintegral_finsetSum (μ:=Measure.pi fun _ => G.μ) univ (fun b _ => hm a b)
  simp_rw [he]
  refine (mul_le_mul_right (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    ha a (X b)) _).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]

end Bulk.Inshore
