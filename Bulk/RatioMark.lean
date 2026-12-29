module

public import Gas.TagSorted
public import BoseGas2D.Gas.LoopGasSplit
public import BoseGas2D.Gas.LoopBoundsChain

/-! # Fixed permutations and the mass available for insertion of one closed leg -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def count (π : Perm ι) : ℝ≥0∞ := ∑ i, if π i = i then 1 else 0

lemma count_map (π : Perm ι) (e : ι ≃ κ) :
    count (e.permCongr π) = count π := by
  rw [count,count,← e.sum_comp]
  simp

lemma count_extend (π : Perm ι) :
    count (sumCongr (finRotate 1) π) = count π + 1 := by
  rw [count,count,Fintype.sum_sum_type,Fin.sum_univ_one]
  simp [Subsingleton.elim (finRotate 1 0) (0 : Fin 1),add_comm]

def price (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (v : ι → S) (w : S) : ℝ≥0∞ :=
  M w w * ENNReal.ofReal (Real.exp (-(∑ i, E w (v i))))

def budget (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (v : ι → S) :=
  ∫⁻ w, price M E v w ∂ν

lemma price_meas (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (v : ι → S) : Measurable (price M E v) :=
  (hM.comp (f:=fun w => (w,w)) (measurable_id.prodMk measurable_id)).mul
    ((measurable_fun_sum _ (fun i _ => hE.comp (f:=fun w => (w,v i))
      (measurable_id.prodMk measurable_const))).neg.exp.ennreal_ofReal)

lemma budget_meas (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E)) :
    Measurable (budget ν M E (ι:=ι)) := by
  refine Measurable.lintegral_prod_right' (f:=fun p : (ι → S) × S => price M E p.1 p.2) ?_
  refine (hM.comp (f:=fun p : (ι → S) × S => (p.2,p.2))
    (measurable_snd.prodMk measurable_snd)).mul ?_
  exact ((measurable_fun_sum _ (fun i _ => hE.comp (f:=fun p : (ι → S) × S => (p.2,p.1 i))
    (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))).neg.exp.ennreal_ofReal)

lemma budget_map (e : ι ≃ κ) (v : κ → S) :
    budget ν M E (v ∘ e) = budget ν M E v := by
  unfold budget price
  refine lintegral_congr fun w => ?_
  simp only [Function.comp_apply]
  exact congrArg (fun t : ℝ => M w w * ENNReal.ofReal (Real.exp (-t))) (e.sum_comp (fun i => E w (v i)))

def base (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (π : Perm ι) (v : ι → S) :=
  links M π v * ENNReal.ofReal (Real.exp (-pairSum E v))

lemma base_meas (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (π : Perm ι) : Measurable (base M E π) :=
  (measurable_links hM π).mul ((measurable_pairSum hE).neg.exp.ennreal_ofReal)

lemma base_map (e : ι ≃ κ) (π : Perm ι) (v : κ → S) :
    base M E (e.permCongr π) v = base M E π (v ∘ e) := by
  rw [base,base,links_permCongr,pairSum_comp]

lemma base_extend (hs : ∀ x y, E x y = E y x) (π : Perm ι) (v : ι → S) (u : Fin 1 → S) :
    base M E (sumCongr (finRotate 1) π) (Sum.elim u v) = base M E π v * price M E v (u 0) := by
  have hmix : pairSum E (Sum.elim u v) = pairSum E v + ∑ i, E (u 0) (v i) := by
    rw [pairSum_sum_elim hs, Fin.sum_univ_one]
    simp [pairSum]
  have hlink : links M (finRotate 1) u = M (u 0) (u 0) := by
    rw [links, Fin.prod_univ_one, Subsingleton.elim (finRotate 1 0) (0 : Fin 1)]
  rw [base,base,price,links_sumCongr,hmix,hlink,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end Bulk.AddOne
