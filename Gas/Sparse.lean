module

public import BoseGas2D.Planar.Currents
public import BoseGas2D.Planar.Cost

/-!
# Many translations of a fixed pattern of erased edges

No translation invariance or independence of the erasures is assumed.
The shifts act on the horizontal coordinate alone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Sparse

open Planar

variable {n : ℕ} [NeZero n] {p : ℝ}

def slide (x : ZMod n) : Equiv.Perm (Edge n) where
  toFun e := ((e.1.1 + x, e.1.2), e.2)
  invFun e := ((e.1.1 - x, e.1.2), e.2)
  left_inv e := by simp
  right_inv e := by simp

def shift (x : ZMod n) (m : Mask n) : Mask n := fun e => m (slide x e)

def copy (S : Finset (Edge n)) (x : ZMod n) : Finset (Edge n) := S.map (slide x).toEmbedding

theorem size (S : Finset (Edge n)) (x : ZMod n) : (copy S x).card = S.card := card_map _

def fits (S U : Finset (Edge n)) : Finset (ZMod n) :=
  univ.filter fun x => Disjoint U (copy S x)

theorem collision (S U : Finset (Edge n)) :
    (univ \ fits S U).card ≤ S.card * U.card := by
  let diff : Edge n × Edge n → ZMod n := fun t => t.2.1.1 - t.1.1.1
  rw [← card_product]
  refine (card_le_card (t := (S ×ˢ U).image diff) ?_).trans card_image_le
  intro x hx
  have h : ¬Disjoint U (copy S x) := by simpa [fits] using hx
  obtain ⟨e,he,hx⟩ := not_disjoint_iff.mp h
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
  refine mem_image.mpr ⟨(b,slide x b),mem_product.mpr ⟨hb,he⟩,?_⟩
  change b.1.1 + x - b.1.1 = _
  abel

theorem mono_copy (S : Finset (Edge n)) (m : Mask n) (x : ZMod n) :
    monomial (copy S x) m = monomial S (shift x m) := by
  simp only [copy, monomial, prod_map]
  rfl

theorem mono_one (S : Finset (Edge n)) (m : Mask n) : monomial S m ≤ 1 := by
  rw [monomial_eq]
  split <;> norm_num

theorem mono_union (U V : Finset (Edge n)) (m : Mask n) :
    monomial (U ∪ V) m = monomial U m * monomial V m := by
  rw [monomial_eq, monomial_eq, monomial_eq]
  simp only [forall_mem_union]
  split_ifs <;> simp_all

def freq (S : Finset (Edge n)) (m : Mask n) : ℝ :=
  (∑ x : ZMod n, monomial (copy S x) m) / (n : ℝ)

theorem freq_one (S : Finset (Edge n)) (m : Mask n) : freq S m ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [freq, div_le_one hn]
  simpa [ZMod.card] using sum_le_sum (s := univ) fun x _ => mono_one (copy S x) m

theorem fit_lt (S U : Finset (Edge n)) (m : Mask n)
    (hsize : (S.card:ℝ) * U.card ≤ n * p ^ S.card)
    (hm : 3 * p ^ S.card ≤ freq S m) :
    2 * (n : ℝ) * p ^ S.card ≤ ∑ x ∈ fits S U, monomial (copy S x) m := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [freq, le_div_iff₀ hn] at hm
  have h : ∑ x ∈ univ \ fits S U, monomial (copy S x) m ≤ (S.card:ℝ) * U.card := by
    refine (sum_le_sum fun i _ => mono_one (copy S i) m).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast collision S U
  have he := sum_sdiff (subset_univ (fits S U)) (f := fun i => monomial (copy S i) m)
  linarith

variable {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

theorem mono_bound (hμ : ErasureBound p μ) (U : Finset (Edge n)) :
    ∫ m, monomial U m ∂μ ≤ p ^ U.card := by
  let A := {m : Mask n | ∀ e ∈ U, m e = true}
  have he : monomial U = A.indicator (fun _ => (1:ℝ)) := by
    funext m
    rw [monomial_eq]
    split_ifs with h
    · rw [Set.indicator_of_mem (by exact h)]
    · rw [Set.indicator_of_notMem (by exact h)]
  rw [he, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
  exact hμ U

def hit (p : ℝ) (S : Finset (Edge n)) : Set (Mask n) := {m | 3 * p ^ S.card ≤ freq S m}

theorem pack (hp : 0 < p) (hμ : ErasureBound p μ) (S : Finset (Edge n)) (r : ℕ)
    (hsize : (S.card:ℝ) * (r * S.card) ≤ n * p ^ S.card)
    (k : ℕ) (U : Finset (Edge n)) (hk : U.card + k * S.card ≤ r * S.card) :
    ∫ m in hit p S, monomial U m ∂μ ≤ (1/2:ℝ)^k * p^U.card := by
  induction k generalizing U with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (setIntegral_le_integral (Integrable.of_finite) (.of_forall (monomial_nonneg U))).trans
      (mono_bound hμ U)
  | succ k ih =>
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    rw [Nat.succ_mul] at hk
    have hu : (S.card:ℝ) * U.card ≤ n * p ^ S.card := by
      refine le_trans ?_ hsize
      gcongr
      exact_mod_cast (show U.card ≤ r * S.card by omega)
    have hs : (2 * (n:ℝ) * p ^ S.card) *
        ∫ m in hit p S, monomial U m ∂μ ≤
        ∑ x ∈ fits S U, ∫ m in hit p S, monomial (U ∪ copy S x) m ∂μ := by
      rw [← integral_const_mul, ← integral_finsetSum _ (fun i _ => Integrable.of_finite)]
      refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
      filter_upwards [ae_restrict_mem (Set.toFinite _).measurableSet] with m hm
      simp only [mono_union, ← mul_sum]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (fit_lt S U m hu hm) (monomial_nonneg _ _)
    have ha (x) (hx : x ∈ fits S U) :
        ∫ m in hit p S, monomial (U ∪ copy S x) m ∂μ ≤ (1/2:ℝ)^k * p^(U.card+S.card) := by
      have he : (U ∪ copy S x).card = U.card + S.card := by
        rw [card_union_of_disjoint (mem_filter.mp hx).2, size]
      rw [← he]
      exact ih _ (by rw [he]; omega)
    have hb := hs.trans (sum_le_sum ha)
    rw [sum_const, nsmul_eq_mul, pow_add] at hb
    have hf : ((fits S U).card:ℝ) ≤ n := by
      exact_mod_cast (card_le_univ (fits S U)).trans_eq (ZMod.card n)
    refine (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (n:ℝ) * p ^ S.card)).mp (hb.trans ?_)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by ring)

theorem hit_le (hp : 0 < p) (hμ : ErasureBound p μ) (S : Finset (Edge n)) (r : ℕ)
    (hsize : (S.card:ℝ) * (r * S.card) ≤ n * p ^ S.card) :
    μ.real (hit p S) ≤ (1/2:ℝ)^r := by
  simpa [monomial] using pack hp hμ S r hsize r ∅ (by simp)

end BoseGas2D.Gas.Sparse
