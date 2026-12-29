module

public import Bulk.RibbonFinite

/-! # Fix a sufficiently long exchange before choosing the box or the time mesh -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Filter Topology Half
variable {x η ε L q y : ℝ} {k N : ℕ}

lemma tune (he : 0 < ε) :
    ∃ η, 0 < η ∧ cost η ≤ Real.exp ε ∧ cost η ^ 2 ≤ Real.exp ε := by
  have h : ContinuousAt cost 0 := by unfold cost; fun_prop (disch := norm_num)
  have h₁ : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr he
  have ha : ∀ᶠ a in 𝓝 (0:ℝ), cost a < Real.exp ε :=
    h.eventually (gt_mem_nhds (by simpa [cost] using h₁))
  have hb : ∀ᶠ a in 𝓝 (0:ℝ), cost a ^ 2 < Real.exp ε :=
    (h.pow 2).eventually (gt_mem_nhds (by simpa [cost] using h₁))
  obtain ⟨η,hη,hh,hg⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and
    ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,hh.le,hg.le⟩

lemma duration (hx : 0 < x) (he : 0 < ε) (hu : ε ≤ 1) (hη : 0 < η) (B : ℕ) :
    ∃ k : ℕ, 0 < k ∧ B ≤ k ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ k*q = ε ∧
      32 ≤ ε*q*x*width η k ^ 3 := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((256/(ε^2*x*η^3))^2)
  let k := a+B+1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv : 256/(ε^2*x*η^3) ≤ Real.sqrt k := by
    apply Real.le_sqrt_of_sq_le
    exact ha.le.trans (Nat.cast_le.mpr (show a ≤ k by unfold k; omega))
  have hw := (div_le_iff₀ (by positivity)).mp hv
  refine ⟨k,hk,by unfold k; omega,ε/k,by positivity,
    (div_le_one (by positivity)).mpr (hu.trans hk'),mul_div_cancel₀ _ (by positivity),?_⟩
  have eq : ε * (ε/k) * x * width η k ^ 3 = Real.sqrt k * (ε^2*x*η^3) / 8 := by
    unfold width
    rw [div_pow,mul_pow,show (Real.sqrt k)^3 = (k:ℝ)*Real.sqrt k by
      rw [pow_succ,Real.sq_sqrt (by positivity)]]
    field_simp
    norm_num
  rw [eq]; linarith

lemma bin_cost (_hx : 0 < x) (he : 0 < ε) (hq : 0 < q) (hy : 0 < y)
    (h : 32 ≤ ε*q*x*y^3) (hl : y ≤ L) (hd : x/2 * L^3 ≤ (N:ℝ)) {m : ℕ}
    (hm : q/2 * N ≤ (m:ℝ)) :
    (Fintype.card (Palette L y):ℝ) ≤ ε*m := by
  have hL := hy.trans_le hl
  have hw : 1 ≤ L/y := (one_le_div hy).mpr hl
  refine (bins_count hy hL).trans ((pow_le_pow_left₀ (by positivity)
    (show L/y+1 ≤ 2*L/y by rw [mul_div_assoc]; linarith) 3).trans ?_)
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ L^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hd (show 0 ≤ ε*q*y^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hm (show 0 ≤ ε*y^3 by positivity)
  linarith only [h₁,h₂,h₃]

lemma choose_sample (_hq : 0 < q) (hu : q ≤ 1) (hN : 2 ≤ q * N) :
    ∃ P : Finset (Fin N), 0 < P.card ∧ q/2*N ≤ (P.card:ℝ) ∧ (P.card:ℝ) ≤ q*N := by
  let m := ⌊q*N⌋₊
  have ha : (m:ℝ) ≤ q*N := Nat.floor_le (by positivity)
  have hb : q*N < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : m ≤ (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.cast_le.mp (ha.trans (mul_le_of_le_one_left (by positivity) hu))
  obtain ⟨P,_,hp⟩ := exists_subset_card_eq hm
  refine ⟨P,?_,?_,?_⟩ <;> rw [hp]
  · exact Nat.cast_pos.mp (by linarith : 0 < (m:ℝ))
  · linarith
  exact ha

lemma sample_error (_he : 0 < ε) (hk : k*q = ε) (hN : k ≤ ε*N)
    {P : Finset (Fin N)} (hp : 0 < P.card) (hu : (P.card:ℝ) ≤ q*N) :
    sampleError P k ≤ 3*ε := by
  have hn : 0 < N := by simpa using hp.trans_le (card_le_univ P)
  have h₁ : (k:ℝ) / N ≤ ε := (div_le_iff₀ (by positivity)).mpr hN
  have h₂ : (P.card:ℝ) / N ≤ q := (div_le_iff₀ (by positivity)).mpr hu
  rw [sampleError,rate,Fintype.card_fin]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]

end Bulk.Ribbon
