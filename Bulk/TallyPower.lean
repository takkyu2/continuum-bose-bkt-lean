module

public import Bulk.TallyNet

/-! # Expected square root of the number of painted pairs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}
open Net


def proceeds (t : State ι) := score (painted t.2) t.1

def payout (X : ι → Point) (t : State ι) :=
  avg (shuffle (send X t.2)) fun α => avg (shuffle (receive X t.1 t.2)) fun β =>
    proceeds (move α β t)

lemma lower [Nonempty ι] {J K : ℕ} {a p q : ℝ} (hp : Plan b J a p q K)
    (j : ℕ) (X : ι → Point) (t : State ι) :
    8*((2^(6*J):ℕ):ℝ) * Route.size b (2^(6*J)) j X t.2 ≤
      payout X t + ((2^(6*J):ℕ):ℝ) * vol b j := by
  obtain ⟨G,hg,hw,hl⟩ := network b (by positivity : 0 < (2:ℕ)^(6*J)) X t.1 t.2
  obtain ⟨P,_,h₁⟩ := hp.enough G j 0
  have h₂ := (mul_le_mul_of_nonneg_right (allowance_le j) (G.cap hp.budget.bpos j).le)
  have h₃ : value G P j 0 ≤ payout X t := by
    unfold value payout
    rw [hw,route_eval]
    refine (shuffle_unit _).mono fun α => (shuffle_unit _).mono fun β => ?_
    exact collapse_left t.1 α β (winner G _ _) t.2 _ (selected hl _ _)
  unfold potential sites at h₁
  rw [hg] at h₁
  unfold Route.size
  unfold cap at h₁ h₂
  linarith only [h₁,h₂,h₃]

lemma point [Nonempty ι] (h : Calibrated b m) (j : ℕ) (X : ι → Point) (t : State ι) :
    3 * (m:ℝ) * vol b j ≤ payout X t + 4*m * deficit b m j X t.2 := by
  obtain ⟨J,a,p,q,K,h,rfl⟩ := h
  have ht := lower h j X t
  have hl := congrArg (fun v => ((2^(6*J):ℕ):ℝ) * v) (deficit_eq b (2^(6*J)) j X t.2)
  have hs := mul_nonneg (Nat.cast_nonneg (2^(6*J)) : (0:ℝ) ≤ _) (size_pos h.budget.bpos j).le
  have hd := mul_nonneg (Nat.cast_nonneg (2^(6*J)) : (0:ℝ) ≤ _) (deficit_nn b (2^(6*J)) j X t.2)
  have h₀ : 0 ≤ payout X t :=
    (shuffle_unit _).nonneg fun _ => (shuffle_unit _).nonneg fun _ => score_nn _ _
  linarith only [ht,hl,hs,hd,h₀]

end Bulk.Tally
