module

public import Gas.Trace

/-!
# Geometric contraction in disjoint time blocks

For a block of length r write C ≤ qP + D with D nonnegative. In a
longer trace keep the other coherence factors on the first term
and bound them by mass on D. This costs only the equilibrium average
of D. No independence of blocks or uniform bound at every cut is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)
  {P Q R C D H : E → E → ℝ≥0∞} {c : ℝ≥0∞}

theorem pair_mono (h : ∀ A B, P A B ≤ Q A B) (g : ∀ A B, C A B ≤ D A B) :
    pair ν P C ≤ pair ν Q D :=
  lintegral_mono fun A => lintegral_mono fun B => mul_le_mul' (h A B) (g B A)

theorem pair_scale_left (hc : c ≠ ∞) (h : ∀ A B, c * P A B = Q A B) :
    c * pair ν P C = pair ν Q C := by
  unfold pair
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun A => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun B => by rw [← mul_assoc,h]

variable [SFinite ν]

theorem pair_split (hQ : Measurable (Function.uncurry Q))
    (hC : Measurable (Function.uncurry C)) (hc : c ≠ ∞)
    (h : ∀ A B, P A B ≤ c * Q A B + D A B) (g : ∀ A B, C A B ≤ H A B) :
    pair ν P C ≤ c * pair ν Q C + pair ν D H := by
  rw [pair_scale_left ν hc (Q := fun A B => c * Q A B) fun _ _ => rfl]
  have hm : Measurable fun p : E × E => c * Q p.1 p.2 * C p.2 p.1 :=
    (hQ.const_mul _).mul (hC.comp measurable_swap)
  unfold pair
  rw [← lintegral_add_left hm.lintegral_prod_right']
  refine lintegral_mono fun A => ?_
  have he : Measurable fun B => c * Q A B * C B A := hm.comp measurable_prodMk_left
  rw [← lintegral_add_left he]
  refine lintegral_mono fun B => (mul_le_mul_left (h A B) _).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_right (g B A) _)

variable {ν} {P' V : ℕ → E → E → ℝ≥0∞} {J r s : ℕ} {q : ℝ≥0∞}

theorem step (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hp : ∀ r, Measurable (Function.uncurry (P' r))) (hv : ∀ r, Measurable (Function.uncurry (V r)))
    (hm : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, c * P' (r + s) A B = conv ν (P' r) (P' s) A B)
    (hn : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, c * V (r + s) A B ≤ conv ν (V r) (V s) A B)
    (hle : ∀ s A B, V s A B ≤ P' s A B)
    (hq : q ≠ ∞) (hb : ∀ A B, V r A B ≤ q * P' r A B + D A B)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hJ : r + s < J) :
    portion ν J P' V (r+s) ≤ q * portion ν J P' V s + pair ν D (P' (J-r)) := by
  let u := J - (r+s)
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h1 : c * pair ν D (P' (J-r)) = pair ν D (conv ν (P' s) (P' u)) := by
    rw [show J - r = s + u by dsimp [u]; omega,pair_scale ν hc' (hm s u hs hu)]
  have h2 : c * portion ν J P' V s = pair ν (P' r) (conv ν (V s) (P' u)) := by
    rw [portion, show J - s = u + r by dsimp [u]; omega, pair_scale ν hc' (hm u r hu hr),
      ← pair_slide ν (hv s) (hp u) (hp r), pair_comm ν (measurable_conv ν (hv s) (hp u)) (hp r)]
  rw [← ENNReal.mul_le_mul_iff_right hc hc', mul_add, mul_left_comm c q, h1, h2]
  refine le_trans ?_ (pair_split ν (hp r) (measurable_conv ν (hv s) (hp u)) hq hb
    (fun A B => lintegral_mono fun Y => mul_le_mul_left (hle s A Y) (P' u Y B)))
  rw [← pair_slide ν (hv r) (hv s) (hp u)]
  rw [portion,pair_scale_left ν hc' (Q := fun A B => c * V (r+s) A B) fun _ _ => rfl]
  exact pair_mono ν (hn r s hr hs) (fun _ _ => le_rfl)

theorem geometric (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hp : ∀ r, Measurable (Function.uncurry (P' r))) (hv : ∀ r, Measurable (Function.uncurry (V r)))
    (hm : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, c * P' (r + s) A B = conv ν (P' r) (P' s) A B)
    (hn : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, c * V (r + s) A B ≤ conv ν (V r) (V s) A B)
    (hle : ∀ s A B, V s A B ≤ P' s A B)
    {a δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hf : ∀ A B, P' r A B ≠ ∞) (hz : pair ν (P' r) (P' (J-r)) ≠ ∞)
    (hU : ∀ A B, H A B ≤ ENNReal.ofReal (1-a) * P' r A B)
    (hV : ∀ A B, H A B + V r A B ≤ P' r A B)
    (hE : ENNReal.ofReal ((1-δ)*(1-a)) * pair ν (P' r) (P' (J-r)) ≤ pair ν H (P' (J-r)))
    {t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*r < J) :
    portion ν J P' V (t*r) ≤
      ENNReal.ofReal (δ + (1-δ)*a^t) * pair ν (P' r) (P' (J-r)) := by
  let D (A B : E) := ENNReal.ofReal (1-a) * P' r A B - H A B
  let Z := pair ν (P' r) (P' (J-r))
  have ha0 := sub_nonneg.mpr ha1
  have hd0 := sub_nonneg.mpr hd1
  have hD (A B : E) : H A B + D A B = ENNReal.ofReal (1-a) * P' r A B :=
    add_tsub_cancel_of_le (hU A B)
  have hb (A B : E) : V r A B ≤ ENNReal.ofReal a * P' r A B + D A B := by
    have hf' := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf A B)) (hU A B)
    rw [← ENNReal.add_le_add_iff_left hf']
    apply (hV A B).trans_eq
    rw [add_left_comm, hD, ← add_mul, ← ENNReal.ofReal_add ha ha0, show a+(1-a) = 1 by ring,
      ENNReal.ofReal_one, one_mul]
  have hcost : pair ν D (P' (J-r)) ≤ ENNReal.ofReal (δ*(1-a)) * Z := by
    have he : (ENNReal.ofReal ((1-δ)*(1-a)) + ENNReal.ofReal (δ*(1-a))) = ENNReal.ofReal (1-a) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (1-δ)*(1-a))) hz
    rw [← ENNReal.add_le_add_iff_left hfin, ← add_mul, he]
    exact (add_le_add hE le_rfl).trans
      (pair_le ν ENNReal.ofReal_ne_top fun A B => (hD A B).le)
  induction t, ht using Nat.le_induction with
  | base =>
    rw [one_mul,pow_one,show δ+(1-δ)*a = a+δ*(1-a) by ring,
      ENNReal.ofReal_add ha (by positivity), add_mul]
    exact (pair_split ν (hp r) (hp (J-r)) ENNReal.ofReal_ne_top hb
      (H := P' (J-r)) fun _ _ => le_rfl).trans (add_le_add le_rfl hcost)
  | succ t ht ih =>
    rw [Nat.succ_mul,add_comm] at hJ ⊢
    refine (step hc hc' hp hv hm hn hle ENNReal.ofReal_ne_top hb hr
      (Nat.mul_pos ht hr) hJ).trans ?_
    refine (add_le_add (mul_le_mul_right (ih (by omega)) _) hcost).trans_eq ?_
    change _ + _ * Z = _ * Z
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_add (by positivity) (by positivity), pow_succ]
    congr 2; ring

end BoseGas2D.Gas.Block
