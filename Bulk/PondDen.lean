module

public import Bulk.CurrentPhysical

/-! # Open kernels with a symmetric weight on the remaining labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pond
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
open Current
variable {G J : Law n} {α β γ R E : ℝ≥0∞} {A x r₀ : ℝ} {X Y : Space}

def Symm (G : Law n) := ∀ (P : Vec Space n) (σ : Perm (Fin n)), G (P ∘ σ) = G P

def mass (v : Space → ℝ≥0∞) (L t : ℝ) (G : Law n) :=
  mean L fun P => G P * symHeat v L t P P

def openEnd (v : Space → ℝ≥0∞) (L t : ℝ) (G : Law n) (p q : Space) :=
  mean L fun P => G P * symHeat v L t (put p P) (put q P)

lemma open_mono (v : Space → ℝ≥0∞) (L t : ℝ) (p q : Space)
    (h : ∀ P, G P ≤ J P) : openEnd v L t G p q ≤ openEnd v L t J p q :=
  mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left (h P) _) _

@[fun_prop] lemma open_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {Ω : Type} [MeasurableSpace Ω] {Z : Ω → Law n} {p q : Ω → Space}
    (hZ : Measurable fun z : Ω × Vec Space n => Z z.1 z.2)
    (hp : Measurable p) (hq : Measurable q) :
    Measurable fun z => openEnd v L t (Z z) (p z) (q z) := by
  unfold openEnd mean
  refine Measurable.const_mul ?_ _
  apply Measurable.lintegral_prod_right
  refine Measurable.mul hZ ?_
  exact phys_meas hv hL ht
    (X:=fun z : Ω × Vec Space n => put (p z.1) z.2) (Y:=fun z => put (q z.1) z.2)
    (by fun_prop) (by fun_prop)

lemma open_add (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hG : Measurable G)
    (J : Law n) (p q : Space) :
    openEnd v L t (fun P => G P + J P) p q = openEnd v L t G p q + openEnd v L t J p q := by
  simp only [openEnd,add_mul]
  apply mean_add
  exact hG.mul (phys_meas hv hL ht (X:=fun P => put p P) (Y:=fun P => put q P)
    (by fun_prop) (by fun_prop))

lemma open_scalar (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hG : Measurable G)
    (c : ℝ≥0∞) (p q : Space) :
    openEnd v L t (fun P => c * G P) p q = c * openEnd v L t G p q := by
  simp only [openEnd,mul_assoc]
  apply mean_const
  exact hG.mul (phys_meas hv hL ht (X:=fun P => put p P) (Y:=fun P => put q P)
    (by fun_prop) (by fun_prop))

open Cut Block in
lemma sym_trade (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : α * β = 1) (P Q : Vec Space n) :
    symHeat v L t P Q ≤ α * symHeat v L t P P + β * symHeat v L t Q Q := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = 2 * s := ⟨t / 2, by positivity, by ring⟩
  have hF := isFold_move hL n
  have hm (X : Vec Space n) := IsInvariantKernel.measurable_right
    (measurable_symHeat hv hL hs) X
  have mm (X : Vec Space n) : Measurable (fun Y => symHeat v L s X Y * symHeat v L s X Y) :=
    (hm X).mul (hm X)
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, mul_add, mul_left_comm _ α,
    mul_left_comm _ β, symHeat_gram hv hL hs, symHeat_gram hv hL hs, symHeat_gram hv hL hs,
    ← lintegral_const_mul α (mm P),← lintegral_const_mul β (mm Q),
    ← lintegral_add_left ((mm P).const_mul α)]
  refine lintegral_mono fun X => ?_
  let a := symHeat v L s P X
  let b := symHeat v L s Q X
  change a*b ≤ α*(a*a) + β*(b*b)
  rcases le_total b (α*a) with ha|ha
  · exact le_add_right ((mul_le_mul_right ha a).trans_eq (by ring))
  have he : a ≤ β*b :=
    (show a = β*(α*a) by rw [← mul_assoc,mul_comm β,h,one_mul]).trans_le (mul_le_mul_right ha β)
  exact le_add_left ((mul_le_mul_left he b).trans_eq (by ring))

lemma open_trade (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hG : Measurable G)
    (h : α * β = 1) (p q : Space) :
    openEnd v L t G p q ≤ α * openEnd v L t G p p + β * openEnd v L t G q q := by
  rw [← open_scalar hv hL ht hG,← open_scalar hv hL ht hG]
  have hm : Measurable (fun P : Vec Space n => α * G P * symHeat v L t (put p P) (put p P)) :=
    (hG.const_mul α).mul (phys_meas hv hL ht (X:=fun P => put p P) (Y:=fun P => put p P)
      (by fun_prop) (by fun_prop))
  unfold openEnd
  rw [← mean_add L hm]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  exact (mul_le_mul_right (sym_trade hv hL ht h _ _) _).trans_eq (by ring)

end Bulk.Pond
