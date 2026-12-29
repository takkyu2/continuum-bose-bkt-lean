module

public import Bulk.HalfTorus
public import Bulk.HalfDeletion

/-! # The ordered propagator with a free marked coordinate -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal
namespace Bulk.Half
open RareArms Chessboard LoopBounds

variable {S : Type} [MeasurableSpace S] {ν : Measure S} {n : ℕ}

def relabel (π : Perm (Fin n)) (A : Matrix ν n) : Matrix ν n :=
  ⟨fun X Y => A.1 (X ∘ π) (Y ∘ π), A.measurable_comp
    (measurable_relabel π measurable_fst) (measurable_relabel π measurable_snd)⟩

lemma relabel_val (π : Perm (Fin n)) (A : Matrix ν n) (X Y : Fin n → S) :
    (relabel π A).1 X Y = A.1 (X ∘ π) (Y ∘ π) := rfl

section
variable [SigmaFinite ν]

lemma relabel_mul (π : Perm (Fin n)) (A B : Matrix ν n) :
    relabel π A * relabel π B = relabel π (A*B) := by
  refine Ker.ext fun X Y => ?_
  simp only [Chessboard.mul_apply,relabel_val]
  exact lintegral_relabel π (fun Z => A.1 (X ∘ π) Z * B.1 Z (Y ∘ π))

lemma relabel_pow (π : Perm (Fin n)) (A : Matrix ν n) (q : ℕ) :
    dyadicPow q (relabel π A) = relabel π (dyadicPow q A) := by
  induction q generalizing A with
  | zero => rfl
  | succ q ih => rw [dyadicPow,relabel_mul,ih]; rfl

lemma tr_relabel (σ : Perm (Fin n)) (A : Matrix ν n) :
    tr (relabel σ A) = tr A := by
  unfold tr
  congr 1
  have h (π : Perm (Fin n)) :
      (∫⁻ X, (relabel σ A).1 X (X ∘ π) ∂confM ν n) =
      ∫⁻ X, A.1 X (X ∘ (σ⁻¹ * (π * σ) : Perm (Fin n))) ∂confM ν n := by
    rw [← lintegral_relabel σ⁻¹]
    refine lintegral_congr fun X => ?_
    rw [relabel_val,show (X ∘ (σ⁻¹ : Perm (Fin n))) ∘ σ = X by funext i; simp]
    rfl
  rw [Finset.sum_congr rfl (fun π _ => h π)]
  exact Equiv.sum_comp ((Equiv.mulRight σ).trans (Equiv.mulLeft σ⁻¹))
    (fun π => ∫⁻ X, A.1 X (X ∘ π) ∂confM ν n)

end

variable {v : Space → ℝ≥0∞} {L t r : ℝ}

lemma heat_drop (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (X Y : Fin (n+1) → Space) :
    (heat hv hL ht (n+1)).1 X Y ≤ pheat L t (Y 0-X 0) * (heat hv hL ht n).1 (drop X) (drop Y) := by
  rw [heat_sum,heat_sum,pheat,← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,
    tsum_prod',← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  simpa only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
    drop,Function.comp_def,add_sub_right_comm] using
    plane_drop hv hL ht X (fun i => Y i + period L ((Fin.cons u w : Fin (n+1) → Fin 3 → ℤ) i))

/-- Speed up only the free coordinate, keeping the full interaction among the others. -/
def wide (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    Matrix (box L) (n+1) :=
  ⟨fun X Y => pheat L (r*t) (Y 0-X 0) * (heat hv hL ht n).1 (drop X) (drop Y),
    (show Measurable fun p : (Fin (n+1) → Space) × (Fin (n+1) → Space) =>
      pheat L (r*t) (p.2 0 - p.1 0) by fun_prop).mul
    ((heat hv hL ht n).measurable_comp (measurable_drop.comp measurable_fst)
      (measurable_drop.comp measurable_snd))⟩

lemma wide_val (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (X Y : Fin (n+1) → Space) :
    (wide hv hL ht r n).1 X Y =
    pheat L (r*t) (Y 0-X 0) * (heat hv hL ht n).1 (drop X) (drop Y) := rfl

lemma wide_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    star (wide hv hL ht r n) = wide hv hL ht r n := by
  refine Ker.ext fun X Y => ?_
  rw [star_apply,wide_val,wide_val,pheat_sub_comm,← star_apply (heat hv hL ht n),heat_star]

lemma wide_join (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    wide hv hL ht r n * wide hv hL ht r n =
      wide hv hL (show 0 < 2*t by positivity) r n := by
  refine Ker.ext fun X Y => ?_
  let f (z : Space) := pheat L (r*t) (z-X 0) * pheat L (r*t) (Y 0-z)
  let G := heat hv hL ht n
  let g (Z : Fin n → Space) := G.1 (drop X) Z * G.1 Z (drop Y)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := (G.measurable_comp measurable_const measurable_id).mul
    (G.measurable_comp measurable_id measurable_const)
  rw [Chessboard.mul_apply,wide_val,← heat_join,show r*(2*t) = r*t+r*t by ring]
  refine Eq.trans ?_ ((int_split (box L) hf hg).trans ?_)
  · exact lintegral_congr fun Z => mul_mul_mul_comm _ _ _ _
  have he : ∫⁻ z, f z ∂box L = pheat L (r*t+r*t) (Y 0-X 0) :=
    lintegral_pheat_mul_pheat hL (by positivity) (by positivity) _ _
  rw [he]
  rfl

lemma wide_pow (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hr : 0 < r) (n q : ℕ) :
    dyadicPow q (wide hv hL ht r n) =
      wide hv hL (show 0 < 2^q*t by positivity) r n := by
  induction q generalizing t with
  | zero => simp [dyadicPow]
  | succ q ih =>
    rw [dyadicPow,wide_join hv hL ht hr,ih]
    congr 1
    ring

end Bulk.Half
