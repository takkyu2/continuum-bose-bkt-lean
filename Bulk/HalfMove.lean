module

public import Bulk.HalfAux

/-! # Cost of swapping two labels after integration in a fixed colour sector -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal
namespace Bulk.Half

variable {S : Type} [MeasurableSpace S] {n : ℕ}
  {A B : (Fin n → S) → ℝ≥0∞} {M : Fin n → (Fin n → S) → ℝ≥0∞}

def Local (s : Fin n → Set S) (A B : (Fin n → S) → ℝ≥0∞)
    (M : Fin n → (Fin n → S) → ℝ≥0∞) : Prop :=
  ∀ (i : Fin n) (X Y : Fin n → S), X i ∈ s i → Y i ∈ s i →
    (∀ k, k ≠ i → X k = Y k) → Covers A B M i X Y

omit [MeasurableSpace S] in
lemma step_move {s : Fin n → Set S} (hl : Local s A B M) {a : Set S}
    {i : Fin n} (hi : a = s i) {W : Fin (n+1) → S}
    (hs : ∀ k, W k ∈ (Fin.cons a s : Fin (n+1) → Set S) k) :
    Covers A B M i (drop W) (drop (move i W)) ∧
    ∀ k, move i W k ∈ (Fin.cons a s : Fin (n+1) → Set S) k := by
  have h0 : W 0 ∈ s i := by simpa [hi] using hs 0
  have h1 (k : Fin n) : W k.succ ∈ s k := by simpa using hs k.succ
  have hk (k : Fin n) (hk : k ≠ i) : move i W k.succ = W k.succ := by
    simp [move,swap_apply_of_ne_of_ne,hk]
  constructor
  · refine hl i _ _ (h1 _) (by simpa [drop,move] using h0) fun k h => (hk k h).symm
  intro k
  refine Fin.cases ?_ (fun l => ?_) k
  · simpa [move,hi] using h1 i
  by_cases h : l = i
  · simpa [move,h] using h0
  rw [hk l h]
  exact hs _

set_option maxHeartbeats 800000 in
lemma int_exchange (ν : Measure S) [IsFiniteMeasure ν] {s : Fin n → Set S}
    (hs : ∀ k, MeasurableSet (s k)) (hA : Measurable A) (hB : Measurable B)
    (hM : ∀ k, Measurable (M k)) (hl : Local s A B M)
    {i j : Fin n} (hne : i ≠ j) (hij : s i = s j) :
    4 * (∫⁻ Y, A Y * B Y ∂slice ν s) ≤
      (∫⁻ Y, A Y * B (Y ∘ swap i j) ∂slice ν s) +
      2 * (∫⁻ Y, M i Y ∂slice ν s) + ∫⁻ Y, M j Y ∂slice ν s := by
  by_cases hz : ν (s i) = 0
  · simp [slice_zero ν s i hz]
  let u : Fin (n+1) → Set S := Fin.cons (s i) s
  have hu : ∀ k, MeasurableSet (u k) := fun k =>
    Fin.cases (by simpa [u] using hs i) (fun l => by simpa [u] using hs l) k
  have hi : u 0 = u i.succ := by simp [u]
  have hj : u 0 = u j.succ := by simp [u,hij]
  let W (X : Fin n → S) := A X * B X
  let U (X : Fin n → S) := A X * B (X ∘ swap i j)
  have hW : Measurable W := hA.mul hB
  have hU : Measurable U := by unfold U; fun_prop
  let p := drop (S:=S) (n:=n)
  let q (X : Fin (n+1) → S) := p (move i X)
  let r (X : Fin (n+1) → S) := p (move j (move i X))
  let b (X : Fin (n+1) → S) := q (move j (move i X))
  have hp : Measurable p := measurable_drop
  have hq : Measurable q := hp.comp (measurable_move _)
  have hr : Measurable r := by unfold r; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have he : (∫⁻ X, W (p X) + W (q X) + W (r X) + W (b X) ∂slice ν u) ≤
      ∫⁻ X, U (p X) + M i (q X) + M j (r X) + M i (b X) ∂slice ν u := by
    apply lintegral_mono_ae
    filter_upwards [in_slice ν hu] with X hX
    have h := step_move hl (i:=i) rfl hX
    have k := step_move hl hij h.2
    have l := step_move hl (i:=i) rfl k.2
    have e := exchange h.1 k.1 l.1
    rw [move_three hne] at e
    dsimp only [W,p,q,r,b,U]
    rw [move_three hne]
    exact e
  have eqp {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ X, f (p X) ∂slice ν u = ν (s i) * ∫⁻ X, f X ∂slice ν s := int_drop ν s _ hf
  have eqq {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ X, f (q X) ∂slice ν u = ν (s i) * ∫⁻ X, f X ∂slice ν s :=
    (int_move ν u i hi (f:=fun X => f (p X)) (hf.comp hp)).trans (eqp hf)
  have eqr {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ X, f (r X) ∂slice ν u = ν (s i) * ∫⁻ X, f X ∂slice ν s :=
    (int_move ν u i hi (f:=fun X => f (p (move j X))) (by fun_prop)).trans
      ((int_move ν u j hj (f:=fun X => f (p X)) (hf.comp hp)).trans (eqp hf))
  have eqb {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ X, f (b X) ∂slice ν u = ν (s i) * ∫⁻ X, f X ∂slice ν s :=
    (int_move ν u i hi (f:=fun X => f (q (move j X))) (by fun_prop)).trans
      ((int_move ν u j hj (f:=fun X => f (q X)) (hf.comp hq)).trans (eqq hf))
  rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
    eqp hW,eqq hW,eqr hW,eqb hW,eqp hU,eqq (hM i),eqr (hM j),eqb (hM i)] at he
  apply (ENNReal.mul_le_mul_iff_right hz (measure_ne_top ν _)).mp
  change ν (s i) * (4 * (∫⁻ Y, W Y ∂slice ν s)) ≤
      ν (s i) * ((∫⁻ Y, U Y ∂slice ν s) + 2 * _ + _)
  convert he using 1 <;> ring

end Bulk.Half
