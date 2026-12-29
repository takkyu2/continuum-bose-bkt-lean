module

public import Bulk.QuayFinite
public import Bulk.QuayGrid

/-! # The cost on every sufficiently fine grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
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

lemma slack {Y : ℕ → ℝ≥0∞} {W : ℝ≥0∞} (hy : Tendsto Y atTop (𝓝 W))
    (hw : W ≤ (r ! : ℝ≥0∞) * (4 * K)) (hk : 0 < K) (hk' : K ≠ ∞) :
    ∀ᶠ j in atTop, Y j ≤ (r ! : ℝ≥0∞) * (5 * K) := by
  have hr : (r ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  refine (hy.eventually (gt_mem_nhds (hw.trans_lt ?_))).mono fun j hj => le_of_lt hj
  rw [ENNReal.mul_lt_mul_iff_right hr (ENNReal.natCast_ne_top _),
    ENNReal.mul_lt_mul_iff_left hk.ne' hk']
  norm_num

lemma empty (hm : n < r*(k+1+1)) (L R s α : ℝ) (O : Fin m → Space)
    (ρ : Perm (Fin n)) (Y : Paths n j) : Harbor.fee L R s α O k r ρ Y = 0 := by
  have hh (U : Finset (Fin n)) : ¬r ≤ (counted ρ (k+1) (bad L R s O k ρ Y) U).card := by
    intro hr
    obtain ⟨g,_⟩ := Deck.permutations hr
    have hh := Fintype.card_le_of_injective _ (g 1).injective
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    exact not_le.mpr hm hh
  simp only [Harbor.fee,Wire.impossible _ hh,ENNReal.ofReal_zero]

lemma grid_cap (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (h : Separated L R O)
    (ht : 16*(2*((k+1:ℕ)*(1/T))) ≤ R^2) (he : Canal.rate D * Mast.cost ≤ Real.exp (-H))
    (hD : 0 ≤ D) (hs : D * √((k+1:ℕ)*(1/T)) ≤ s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hx : α ≤ x)
    (hp : ∀ a ≤ n, Current.laplace v L T x (Cane.field L R O) a ≤ fac (x*B) * Surf.Z v L T a)
    (hz : ∀ i : ℕ, i+1 ≤ n → Shore.den v L T i / Shore.den v L T (i+1) ≤ Real.exp y)
    (r : ℕ) :
    ∀ᶠ j in atTop, sample hv hL T n j (Harbor.fee L R s α O k r) ≤
      5*(fac (α*B+(y*(k+1:ℕ)-H)*r) * Surf.Z v L T n) := by
  rcases lt_or_ge n (r*(k+1+1)) with hn|hn
  · exact .of_forall fun j => by simp [sample,Anchor.grid,empty hn]
  obtain ⟨p,hl⟩ := Nat.exists_eq_add_of_le hn
  have hf := finite hv hL hT hR h (Nat.succ_pos k) hl ht he ha hx hp hz
  have hh := total_limit hv hL (one_div_pos.mpr hT) (show 0 < (k+1:ℕ)*(1/T) by positivity)
    α R D O r p
  have zw : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
  filter_upwards [slack hh hf (pos_iff_ne_zero.mpr (mul_ne_zero (fac_pos _).ne' zw.ne'))
    (ENNReal.mul_ne_top (fac_fin _) ENNReal.ofReal_ne_top)] with j hj
  rw [← ENNReal.mul_le_mul_iff_right
    (show (r ! : ℝ≥0∞) ≠ 0 by exact_mod_cast r.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  obtain ⟨a,haeq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (k+1)*(j+1) ≠ 0 by positivity)
  have ht' : (k+1:ℕ)*(1/T) = (a+1:ℕ)*((1/T)/(j+1)) := by
    rw [show a+1 = (k+1)*(j+1) from haeq.symm];push_cast;field_simp
  exact (Anchor.reduce hv.measurable haeq.symm hL (by positivity) hD ht' hs ha ha' O R
    (cutoff hv hL) hl).trans hj

end Bulk.Quay
