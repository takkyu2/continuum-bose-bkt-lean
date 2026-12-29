module

public import Bulk.TagTransfer

/-! # Exchangeability and a bound on the longest physical cycle -/

public section
noncomputable section
open Finset Equiv
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (sector sorted sector_map relabel mem size)
namespace Bulk.Tag
open Limit

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

theorem mono (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {F G : Perm (Fin n) → ℝ}
    (h : ∀ π, F π ≤ G π) :
    boseMean v L T n (fun π _ => F π) ≤ boseMean v L T n (fun π _ => G π) := by
  rw [mean_eq,mean_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (h π) ?_) (by positivity))
    (partition_pos hv hL hT _).le
  exact weight_nonneg (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT)) _

theorem scale (v : Space → ℝ≥0∞) (L T c : ℝ) (F : Perm (Fin n) → ℝ) :
    boseMean v L T n (fun π _ => c * F π) = c * boseMean v L T n (fun π _ => F π) := by
  rw [mean_eq,mean_eq]
  unfold mass
  simp_rw [mul_assoc c,← Finset.mul_sum]
  ring

theorem add (v : Space → ℝ≥0∞) (L T : ℝ) (F G : Perm (Fin n) → ℝ) :
    boseMean v L T n (fun π _ => F π + G π) =
      boseMean v L T n (fun π _ => F π) + boseMean v L T n (fun π _ => G π) := by
  rw [mean_eq,mean_eq,mean_eq]
  unfold mass
  simp_rw [add_mul,sum_add_distrib]
  ring

theorem sum_mean {ι : Type*} [Fintype ι] (v : Space → ℝ≥0∞) (L T : ℝ) (F : ι → Perm (Fin n) → ℝ) :
    boseMean v L T n (fun π _ => ∑ i, F i π) = ∑ i, boseMean v L T n (fun π _ => F i π) := by
  simp_rw [mean_eq,mass,Finset.sum_mul]
  rw [sum_comm,← Finset.sum_div,← Finset.mul_sum]

theorem z_label {v : Space → ℝ≥0∞} (L T : ℝ) (m j : ℕ) (e : Perm (Fin n)) (f : ℕ → ℝ) (i : Fin n) :
    z v L T m j (fun π : Perm (Fin n) => f (orbit π (e i)).card) =
      z v L T m j (fun π : Perm (Fin n) => f (orbit π i).card) := by
  unfold z
  rw [← Equiv.sum_comp e.permCongr]
  simp_rw [relabel,card_map,sector_map]

theorem any_label (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (i : Fin (n+1)) :
    boseMean v L T (n+1) (fun π _ => f (orbit π i).card) = tagMean v L T n f := by
  have h (m j : ℕ) := z_label (v := v) L T m j (swap 0 i) f 0
  simp only [swap_apply_left] at h
  unfold tagMean
  exact le_antisymm
    (compare hv hL hT (fun _ => hf _) (fun _ => hf _) fun m j => (h m j).le)
    (compare hv hL hT (fun _ => hf _) (fun _ => hf _) fun m j => (h m j).ge)

theorem all_labels (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    boseMean v L T (n+1) (fun π _ => ∑ i, f (orbit π i).card) =
      ((n+1 : ℕ) : ℝ) * tagMean v L T n f := by
  rw [sum_mean v L T (fun i π => f (orbit π i).card)]
  simp_rw [any_label hv hL hT hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem orbit_eq {ι : Type} [Fintype ι] {π : Perm ι} {i j : ι} (h : j ∈ orbit π i) :
    orbit π j = orbit π i := by
  have h' := (mem _ _ _).mp h
  ext k
  rw [mem,mem]
  exact ⟨h'.trans, h'.symm.trans⟩

open Classical in
theorem event (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (d : ℝ) * Real.exp (c * d) * boseMean v L T (n+1)
      (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤
      ((n+1 : ℕ) : ℝ) * tagMean v L T n (fun k => Real.exp (c * k)) := by
  rw [← scale,← all_labels hv hL hT (fun k => (Real.exp_pos (c * k)).le)]
  refine mono hv hL hT fun π => ?_
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      rw [mul_one]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit π i))
        fun _ _ _ => (Real.exp_pos _).le)
      rw [sum_congr rfl (g := fun _ => Real.exp (c * (orbit π i).card))
        (fun j hj => by rw [orbit_eq hj]),sum_const,nsmul_eq_mul]
      gcongr
  · rw [mul_zero]
    exact sum_nonneg fun _ _ => (Real.exp_pos _).le

end Bulk.Tag
