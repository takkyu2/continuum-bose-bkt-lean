module

public import Bulk.WalkCost
public import Bulk.WalkSubset
public import Bulk.TurnTag

/-! # From the longest real cycle to the proportion of long labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}


open BoseGas2D.Gas (orbit)

def labels (x : ℝ) (π : Perm (Fin n)) : ℝ :=
  ∑ i, if x ≤ ((orbit π i).card:ℝ) then 1 else 0

lemma labels_nn (x : ℝ) (π : Perm (Fin n)) : 0 ≤ labels x π :=
  sum_nonneg fun i _ => by split <;> norm_num

def giant (x : ℝ) (π : Perm (Fin n)) : ℝ≥0∞ := ENNReal.ofReal (labels x π / n)

lemma giant_le (x : ℝ) (π : Perm (Fin n)) : giant x π ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have hh : labels x π ≤ n := by
    have he (i : Fin n) : (if x ≤ ((orbit π i).card:ℝ) then 1 else 0 : ℝ) ≤ 1 := by
      split <;> norm_num
    simpa [labels] using sum_le_sum (s:=univ) fun i _ => he i
  cases n with
  | zero => simp
  | succ n => exact (div_le_one (by positivity)).mpr hh

lemma above {x : ℝ} (hx : 0 ≤ x) (π : Perm (Fin n)) :
    ENNReal.ofReal (longest π) ≤ ENNReal.ofReal x + ENNReal.ofReal n * giant x π := by
  cases n with
  | zero =>
    have he := long_le π
    simp at he
    rw [ENNReal.ofReal_of_nonpos he]
    exact bot_le
  | succ n =>
    rw [giant,← ENNReal.ofReal_mul (by positivity),mul_div_cancel₀ _ (by positivity),
      ← ENNReal.ofReal_add hx (labels_nn ..)]
    exact ENNReal.ofReal_le_ofReal (Turn.tag_det π hx)

lemma scale (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (n j : ℕ) (K : ℝ≥0∞)
    {F : Perm (Fin n) → Paths n j → ℝ≥0∞} (hf : ∀ π, Measurable (F π)) :
    sample hv hL T n j (fun π P => K * F π P) = K * sample hv hL T n j F := by
  simpa using combine hv hL T n j (fun _ : Unit => K) {()} (fun _ => F) (fun _ => hf)

lemma longest_le (hv : IsRepulsive v) (hL : 0 < L) (T x : ℝ) (hx : 0 ≤ x) (n j : ℕ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) :
    mean hv hL T α (n:=n) (j:=j) (fun _ π _ => ENNReal.ofReal (longest π)) ≤
      ENNReal.ofReal x * sample hv hL T n j (fun _ _ => 1) +
      ENNReal.ofReal n * sample hv hL T n j (fun π _ => giant x π) := by
  let F : Test n j := fun _ _ _ => ENNReal.ofReal x * 1
  let R : Test n j := fun _ π _ => ENNReal.ofReal n * giant x π
  refine le_trans (mono hv hL T α (R:=fun W π P => F W π P + R W π P)
    (fun _ π _ => by simpa [F,R] using above hx π)) ?_
  rw [plus hv hL T α (F:=F) (R:=R) (fun _ _ => measurable_const) (fun _ _ => measurable_const)]
  unfold F R
  rw [Walk.constant hv hL T ha ha',Walk.constant hv hL T ha ha',
    scale hv hL T n j _ (F:=fun _ _ => 1) (fun _ => measurable_const),
    scale hv hL T n j _ (F:=fun π _ => giant x π) (fun _ => measurable_const)]

end Bulk.Walk
