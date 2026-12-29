module

public import Bulk.SheetCode
public import Bulk.SheetKernel
public import Bulk.QuotaAverage

/-! # Lifting finite tests to unrestricted lower bounds on joint planar winding -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Classical
open scoped ENNReal Nat
open Cut Phase Block Limit GridLower
variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

lemma open_cost (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hr : 1 ≤ r) (z : Plane) {p : ℝ → ℝ} (hp : Measurable p)
    {W : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hcut : ∀ A b (g : (Fin n → Plane) → ℝ), Measurable g → (∀ y (σ : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
        g (fun i => y (σ i) + period L (u i)) = g y) →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (p (level z L y - g y))) (A B : Fin n → Plane) :
    (∑' g : Move n, W A (move L g B)) ≤
      ∑' g : Move n, armsKernel v L T m j (2*r) A (move L g B) *
        ENNReal.ofReal (p (projected z g.shift)) := by
  rw [split_weight hv hT m j hr (fun u => p (projected z u)) A B]
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n:=n) hv L hT m j r
  have hl := measurable_level (n:=n) z L
  have f' : Bulk.Cut.IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) :=
    ⟨hF.mul,hF.measurable,hF.fold,hF.ne_zero,hF.ne_top⟩
  have k' : Bulk.Cut.IsInvariantKernel (move (n:=n) L) (armsKernel v L T m j r) :=
    ⟨hK.measurable,hK.inv⟩
  obtain ⟨Q,hQ,hQ',h⟩ := Bulk.Roll.predict_to f' k' k' hl (level_move z hL) A B hp.ennreal_ofReal
    (fun i y => center z L A y + code z i)
    (fun i => (measurable_center z L A).add_const _)
    (fun i g y => by rw [center_invariant z hL A g y])
    (center_full z L A) (fun Y => Phase.finite hv hL hT _ _ _ _ Y B)
  refine le_trans ?_ h
  let o := fun y => Q y + level z L A
  have ho : Measurable o := hQ.add_const _
  have hi (x : Fin n → Plane) (σ : Perm (Fin n)) (v : Fin n → Fin 2 → ℤ) :
      o (fun i => x (σ i) + period L (v i)) = o x := by
    exact congrArg (· + level z L A) (hQ' ⟨σ,v⟩ x)
  have hKA := IsInvariantKernel.measurable_right hK.measurable A
  have hm (g : Move n) : Measurable (fun y =>
      middleDensity v L T m j r A (move L g B) y * ENNReal.ofReal (p (level z L y-o y))) :=
    (hKA.mul (IsInvariantKernel.measurable_left hK.measurable _)).mul
      (hp.comp ((measurable_level _ _).sub ho)).ennreal_ofReal
  refine (tsum_le_tsum fun g => hcut A (move L g B) o ho hi).trans_eq ?_
  rw [← lintegral_tsum fun g => (hm g).aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [middleDensity,show level z L y - o y = level z L y - level z L A - Q y by
    unfold o; change level z L y - (Q y + level z L A) = _;ring]
  ac_rfl

lemma cover (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hr : 1 ≤ r) {z : Plane} (hz : z 0 ≠ 0) {u : ℕ} (hu : 1 ≤ u)
    {W : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W))
    (hcut : ∀ p, Bulk.Roll.Short (pad z) u p → ∀ A b (g : (Fin n → Plane) → ℝ), Measurable g → (∀ y (σ : Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
        g (fun i => y (σ i) + period L (u i)) = g y) →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (p (level z L y - g y))) :
    Bulk.Roll.Covers (pad z) u (fun g : Move n => projected z g.shift) (move L)
      (armsKernel v L T m j (2*r)) (mass (move L) W) := by
  have hF := isFold_move hL n
  refine ⟨Measurable.tsum fun g =>
      hW.comp (measurable_fst.prodMk ((hF.measurable g).comp measurable_snd)),fun A B => ?_⟩
  refine Bulk.Roll.grant hz hu (fun g => ⟨embed (∑ i, g.shift i),?_⟩)
    (Phase.finite hv hL hT m j n (2*r) A B) ?_
  · rw [pad_code,shift_code]
  intro p hp c
  refine open_cost hv hL hT hr z (p:=fun x => p (x+c)) (hp.meas.comp (measurable_id.add_const _))
    (W:=W) ?_ A B
  intro X Y g hg hi
  refine (hcut p hp X Y (fun y => g y-c) (hg.sub_const _) (fun y σ v => by rw [hi])).trans_eq ?_
  exact lintegral_congr fun y => by rw [sub_sub_eq_add_sub,add_sub_right_comm]

end BoseGas2D.Gas.Sheet
