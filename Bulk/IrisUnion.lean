module

public import Bulk.IrisHigh
public import Bulk.IrisHeavy

/-! # An unconditional inverse-volume estimate for a shortfall of the paid marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Iris
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}


variable [NeZero X.N] {hj : 2*(j+1) ≤ J}

def lost (X : Par) (q δ : ℝ) (hj : 2*(j+1) ≤ J) (w : Legs n J) : ℝ≥0∞ :=
  low X q δ (firsts hj w) (seconds hj w) (ends hj w)

lemma by_set (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ)
    (hd : δ ≤ 1/6) (hρ : 0 ≤ ρ) (hs : 0 < X.s) (hd0 : 0 ≤ δ) (hc : 4*c ≤ δ)
    (hq : 2*q ≤ δ) (hn : ρ*X.s^3*(X.N:ℝ)^3/2 ≤ n)
    (hj : 2*(j+1) ≤ J) (w : Legs n J) :
    lost X q δ hj w ≤ ∑ U, heavy X ρ c C δ hj U w := by
  let U := Finset.univ.filter fun x => ¬ ready X ρ c C (firsts hj w) (seconds hj w) (ends hj w) x
  have hu : spoiled X ρ c C hj U w := fun x hx => (Finset.mem_filter.mp hx).2
  have hw : (boxCount X.L X.N U (fun i => w i 0) : ℝ) =
      ∑ x, waste X ρ c C (firsts hj w) (seconds hj w) (ends hj w) x := by
    unfold U
    rw [CountBound.boxCount_eq_sum,Finset.sum_filter]
    rfl
  unfold lost low
  split
  next hh =>
    have hx : δ*n ≤ (boxCount X.L X.N U (fun i => w i 0) : ℝ) := by
      rw [hw]
      exact le_of_not_gt fun h => hh.not_ge (high hL hν ha hb hK hδ hd hρ hs hd0 hc hq hn h.le)
    refine le_trans ?_ (Finset.single_le_sum (f:=fun V => heavy X ρ c C δ hj V w)
      (fun _ _ => bot_le) (Finset.mem_univ U))
    rw [heavy,ite_eq_left ⟨hu,hx⟩]
  · exact bot_le

lemma shortfall (h : Fair X ρ T c C θ n hj) (hv : Measurable X.v)
    (hL : 0 < X.L) (hT : 0 < T) (hD : 0 < D) (hd : 0 < δ) (hd' : δ ≤ 1/6)
    (hn : 0 < n) (hρ : 0 < ρ) (hs : 0 < X.s) (hn' : ρ*X.L^3/2 ≤ n)
    (hm : 8*D ≤ δ*(ρ*X.s^3)) (hθ : 0 ≤ θ) (ht : θ ≤ rate D δ)
    (htail : Tail X.v X.L T ρ D X.m n X.N J)
    (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ)
    (hc : 4*c ≤ δ) (hq : 2*q ≤ δ) :
    gridMean X.v X.L T X.m (lost X q δ hj (n:=n)) ≤ ENNReal.ofReal (4/(X.N:ℝ)^3) := by
  have hh : ρ*X.s^3*(X.N:ℝ)^3/2 ≤ n := by unfold Par.L at hn'; linarith only [hn']
  refine le_trans (CountBound.gridMean_mono
    (by_set hL hν ha hb hK hδ hd' hρ.le hs hd.le hc hq hh hj)) ?_
  rw [Environment.gridMean_sum hv hL hT _ (heavy_meas hv ρ c C δ hj)]
  refine (Finset.sum_le_sum fun U _ => heavy_le h hD hd hn (by positivity) hh hm hθ ht htail U).trans ?_
  have hk := NeZero.pos X.N
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_finset,
    show Fintype.card (Cell X.N) = X.N^3 by simp [Cell,ZMod.card],← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast subset_total (X.N^3) (by positivity)

end Bulk.Iris
