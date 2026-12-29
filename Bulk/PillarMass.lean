module

public import Bulk.PillarExchange

/-! # The number of active wires with a uniform error in expectation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

def rich (G : Network ι V b m) (j : ℕ) (x : Point) :=
  7 * vol b j ≤ 8 * (sites G j x).card

lemma sites_le (G : Network ι V b m) (j : ℕ) (x : Point) :
    ((sites G j x).card:ℝ) ≤ vol b j := by
  rw [← cast_size b j x]
  exact_mod_cast Finset.card_le_card (show sites G j x ⊆ descend b j x from leaves_in _ _ _ _)

lemma rich.mass (hy : rich G j y) (R : Finset ι) :
    7/8 * cap b m j ≤ 64 * (pool G R j y).card +
      32 * m * miss G j y (sites G j y) R := by
  have h := Finset.sum_le_sum (fun z (hz : z ∈ retained G R j y) => wire_many hz)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,debit_sum (fun _ hz => kept_primary hz),
    Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have he : ((sites G j y).card:ℝ) ≤ (retained G R j y).card +
      miss G j y (sites G j y) R := by
    have h1 : (((sites G j y) \ (retained G R j y)).card:ℝ) ≤ miss G j y (sites G j y) R := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset (s := sites G j y) (t := retained G R j y))
        (f := fun z => mark (z ∉ retained G R j y)) (fun _ _ _ => mark_nn _))
      simp only [Finset.sum_congr rfl (fun z (hz : z ∈ sites G j y \ retained G R j y) =>
        mark_true (Finset.mem_sdiff.mp hz).2),Finset.sum_const,nsmul_eq_mul,mul_one,le_refl]
    rw [Finset.card_sdiff_of_subset (retained_sub G R j y),
      Nat.cast_sub (Finset.card_le_card (retained_sub G R j y))] at h1
    linarith
  unfold rich at hy
  unfold pool cap
  linarith only [h,mul_le_mul_of_nonneg_left (show 7/8 * vol b j ≤ (retained G R j y).card +
     miss G j y (sites G j y) R by linarith) (Nat.cast_nonneg m : (0:ℝ) ≤ _)]

def leader (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x : Point) (π : Perm ι) :=
  winner G π (pool G (active π P) j x)

def reach (G : Network ι V b m) (P : Finset ι) (j : ℕ) (x y : Point) :=
  avg G.weight fun π => count π (pool G (active π P) j y) (leader G P j x π)

lemma Guard.spread (hg : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hp : P.card ≤ F)
    (hr : reserveAll G j C p P) (hy' : rich G j y)
    (hL : cap b m j / 8 ≤ value G P j x) :
    cap b m j / 1024 ≤ reach G P j x y := by
  let L := cap b m j
  let H := fun π => peak G π (pool G (active π P) j x)
  let Z := fun π => (pool G (active π P) j y).card
  let M := fun π => miss G j y (sites G j y) (active π P)
  have h0 : 0 < L := G.cap hg.budget.bpos j
  have h1 (π : Perm ι) : 7/8 * L * H π ≤ 64 * ((Z π:ℝ) * H π) +
      32 * m * M π * L := by
    have hh : H π ≤ L := (peak_le _ _ _).trans (pool_card G _ _ _)
    have h2 : 7/8 * L ≤ 64 * (Z π:ℝ) + 32 * m * M π := hy'.mass _
    have hn : 0 ≤ M π := miss_nn _ _ _ _ _
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ H π from peak_nn _ _ _),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 32 * m * M π by positivity)]
  have h2 := G.unit.mono h1
  rw [avg_left,avg_add,avg_left,avg_right,avg_left] at h2
  have h3 : avg G.weight (fun π => (Z π:ℝ) * H π) ≤
      L * reach G P j x y + 6*q*L^2 := hg.exchange hc hx hy hp hr (leader G P j x)
  have h4 : 32 * m * avg G.weight M ≤ L * (2*q) := by
    refine (mul_le_mul_of_nonneg_left ((hr _ hy).expect_miss hg.budget (Finset.Subset.refl _))
      (by positivity : (0:ℝ) ≤ 32*m)).trans ?_
    unfold L cap
    rw [mul_assoc (32*(m:ℝ))]
    have := hg.budget.qpos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sites_le _ _ _) (by positivity))
      (by positivity)
  change L / 8 ≤ avg G.weight H at hL
  apply (mul_le_mul_iff_right₀ h0).mp
  change L * (L / 1024) ≤ _
  linarith only [h2,h3,mul_le_mul_of_nonneg_right h4 h0.le,
    mul_le_mul_of_nonneg_left hL h0.le,
    mul_le_mul_of_nonneg_right hg.tiny (sq_nonneg L),sq_nonneg L]

end Bulk.Net
