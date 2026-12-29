module

public import Bulk.NetQuota

/-! # A positive fraction in one cycle from the comparison at one site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε : ℝ} {K : ℕ}

def tag (G : Network ι V b m) (z : Point) := G.label z (0,⟨0,by have := G.pos; omega⟩)

lemma local_count (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x z : Point)
    (π : Perm ι) (i : ι) :
    count π (pane G R j x 0 z) i =
      ∑ l, mark (z ∈ retained G R j x) * mark (G.label z l ∈ R) * hit π i (G.label z l) := by
  rw [count,← pane_debit,descend_zero,Finset.sum_singleton]
  by_cases hz : z ∈ retained G R j x
  · rw [ite_eq_left hz,debit,ite_eq_left (kept_primary hz)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : G.label z l ∈ R <;> simp [h,hz]
  · simp [hz]

lemma local_floor (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hz : y ∈ sites G j x) :
    (32*m:ℝ) * (1/2 - 2*q - p) ≤
      avg G.weight (fun π => peak G π (pane G (active π P) j x 0 y)) := by
  have hy := site_primary hz
  let i := tag G y
  refine le_trans ?_ (G.unit.mono fun π => peak_ge G π (pane G (active π P) j x 0 y) i)
  simp_rw [local_count]
  let H := fun l π => mark (y ∈ retained G (active π P) j x) *
      mark (G.label y l ∈ active π P) * hit π i (G.label y l)
  rw [avg_sum G.weight Finset.univ H]
  have hc : (32*m:ℝ) * (1/2 - 2*q - p) =
      ∑ _l : Slot m, (1/2 - 2*q - p) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card]; push_cast; rfl
  rw [hc]
  refine Finset.sum_le_sum fun l _ => ?_
  have he : G.tail i = G.tail (G.label y l) := by simp [i,tag,G.source y hy]
  have hu := G.uniform.join_prob G.unit he
  have h1 := h.single hz hy l
  have h2 := h.lost hb hz
  have h3 (π : Perm ι) :
      hit π i (G.label y l) - mark (y ∉ retained G (active π P) j x) -
        mark (G.label y l ∉ active π P) ≤ H l π := by
    have hl := hit_mem π i (G.label y l)
    by_cases a : y ∈ retained G (active π P) j x <;>
      by_cases b : G.label y l ∈ active π P <;> simp [H,a,b,-mem_active] <;> linarith [hl.1,hl.2]
  have h4 := G.unit.mono h3
  rw [avg_sub,avg_sub] at h4
  unfold chance at h1 h2
  linarith

lemma base_quota (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hs : Scale b m a P.card 0 ε)
    (hq : p + 2*q + sliceError j ε ≤ 1/4) (hz : y ∈ sites G j x) :
    (32*m:ℝ)/4 ≤ quota G P j x 0 y := by
  have h1 := (local_floor h hb hz).trans (compare_peak G hb.wide he (Nat.zero_le j) hs x y)
  rw [cap_zero] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg m : (0:ℝ) ≤ _)]

def potential (G : Network ι V b m) (j : ℕ) (x : Point) :=
  (sites G j x).card * ((32*m:ℝ)/4)

lemma base_value (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (he : 0 ≤ ε) (hs : Scale b m a P.card 0 ε)
    (hq : p + 2*q + sliceError j ε ≤ 1/4) :
    potential G j x ≤ value G P j x := by
  unfold potential
  have heq := quota_sum G P j 0 x
  rw [Nat.add_zero] at heq
  rw [← nsmul_eq_mul,← Finset.sum_const,← heq]
  exact (Finset.sum_le_sum (fun _ hz => base_quota h hb he hs hq hz)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (leaves_in _ _ _ _) (fun _ _ _ => quota_nn _ _ _ _ _ _))

end Bulk.Net
