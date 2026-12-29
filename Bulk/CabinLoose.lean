module

public import Bulk.CabinSmall

/-! # A mesh-independent criterion on the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


lemma enough (s : ℝ) : ∃ D : ℝ, 1 ≤ D ∧ s ≤ D ∧ Canal.rate D ≤ portion s := by
  obtain ⟨D,hD,he⟩ := Canal.small (portion_pos s)
  refine ⟨max D s,hD.trans (le_max_left ..),le_max_right ..,le_trans ?_ he⟩
  unfold Canal.rate
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (zero_le_one.trans hD) (le_max_left D s) 2
  linarith

lemma count (hT : 0 < T) (hd : 0 < d) (ht : (√T)^3 ≤ A*d)
    (hn : (n:ℝ)*(1/T)*d ≤ 1) :
    (n:ℝ)/√(1/T) ≤ A := by
  have hA : 0 < A := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) hd.le
  calc
    _ = (n:ℝ)*(1/T)*(√T)^3 := by
      rw [Real.sqrt_div (by norm_num),Real.sqrt_one,pow_succ,Real.sq_sqrt hT.le]
      field_simp
    _ ≤ (n:ℝ)*(1/T)*(A*d) := by gcongr
    _ = A*((n:ℝ)*(1/T)*d) := by ring
    _ ≤ A := by simpa using mul_le_mul_of_nonneg_left hn hA.le

theorem loose (hv : Measurable v) (g : Guard v C R) (hu : 0 < A) (s H : ℝ)
    (hδ : 0 < δ) (hq : 0 < q) (hq' : q ≤ 1/2) (hD : 1 ≤ D) :
    ∃ W d₀ : ℝ, 1 ≤ W ∧ s ≤ W ∧ 0 < d₀ ∧
    ∀ {d T b L h r : ℝ} {j k a : ℕ} (ha : a+1 = (k+1)*(j+1)),
      0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ A*d → 0 < h → h ≤ 1 → duration h j = 1/T →
      duration h a*d ≤ 1 → 2*√(1+duration h a) < L → R ≤ r →
      r = W*√(duration h a) → 0 < b → δ ≤ d*b^3 → Loose ha v C R L h r s A H b q D := by
  obtain ⟨W,hW,hw,hw'⟩ := enough s
  obtain ⟨d₀,h₀,hm⟩ := small_rate g.pos (inflation_pos s C A H) hδ
    (price_pos hq (zero_lt_one.trans_le hD)) hu
  refine ⟨W,d₀,hW,hw,h₀,?_⟩
  intro d T b L h r j k a ha hd hd' ht ht' hh hh' he htd hl hr hr' hb hδ'
  refine ⟨⟨hv,g,hh,hh',hl,hr,?_,?_,W,zero_le_one.trans hW,hw',hr'⟩,hb,hq,hq',hD,?_⟩
  · rw [total ha,he] at htd
    rw [he]; exact count ht hd ht' htd
  · rw [hr'];gcongr
  rw [he]
  exact hm hd hd' ht ht' (duration_pos hh a) htd hb hδ'

end Bulk.Cabin
