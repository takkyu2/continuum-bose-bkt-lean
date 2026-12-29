module

public import Bulk.RibbonProjection
public import Bulk.RibbonTransfer
public import Bulk.CutUpper

/-! # Estimate the length of one tagged cycle after averaging over the sample -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Wire Half Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L c η ε r : ℝ} {n k B : ℕ}
  {P : Finset (Fin (n+1))} {f : ℝ → ℝ}

lemma expect_avg {ι : Type} [Fintype ι] (v : Space → ℝ≥0∞) (L : ℝ)
    (w : ι → ℝ) (F : ι → Perm (Fin n) → ℝ) :
    expect v L (fun π => avg w (fun i => F i π)) = avg w (fun i => expect v L (F i)) := by
  simp only [expect,avg]
  rw [Tag.sum_mean _ _ _ (fun i π => w i * F i π)]
  simp only [Tag.scale]

lemma expect_probe (hv : IsRepulsive v) (hL : 0 < L) (n : ℕ) (hf : Probe f) :
    expect v L (n:=n+1) (labelProbe f) =
      tagMean v L 1 n (fun j => f (j/((n+1:ℕ):ℝ))) := by
  have he : labelProbe f (ι:=Fin (n+1)) = fun π => (((n+1:ℕ):ℝ))⁻¹ * fullProbe f π := by
    funext π
    simp only [labelProbe,rate,fullProbe,Fintype.card_fin,div_eq_inv_mul]
  rw [he,expect,Tag.scale,mean_full hv hL one_pos n hf,inv_mul_cancel_left₀ (by positivity)]

lemma average_marks (hv : IsRepulsive v) (hL : 0 < L) (hk : 0 < k) (hm : 0 < P.card)
    (hη : 0 < η) (hc : 1 ≤ c) (h₁ : cost η ≤ c) (h₂ : cost η ^ 2 ≤ c)
    (hf : Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) (t : ℝ) :
    expect v L (leftover P k f) ≤
      (Fintype.card (Palette L (width η k)):ℝ) + 1 + 16*t +
      (16 * Real.exp (-t) * c^P.card) * (partZ 0 L (n+1) / partZ v L (n+1)) := by
  unfold leftover
  rw [expect_avg _ _ Ribbon.law (fun σ π => residual P.card f π (active π (draw P σ) k))]
  apply unit.bound
  intro σ
  simpa only [draw_card] using marked hv hL hk (P:=draw P σ) (by simpa using hm) hη hc h₁ h₂ hf hg t

lemma mean_projection (hv : IsRepulsive v) (hL : 0 < L) (hm : 0 < P.card)
    (hB : B ≤ k) (hf : Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (hp : 1 ≤ ε^2 * P.card) :
    P.card * tagMean v L 1 n (fun j => f (j/((n+1:ℕ):ℝ))) ≤ expect v L (leftover P k f) +
      P.card * (primitive f r + expect v L (n:=n+1) (fun π => extraMass π B r) +
        ε + sampleError P k) := by
  rw [← expect_probe hv hL n hf]
  unfold expect
  rw [← Tag.scale]
  have h := Tag.mono hv hL one_pos (n:=n+1)
    (fun π => project π hm hB hf hg hr he hp)
  rw [Tag.add,Tag.scale,Tag.scale,Tag.add,Tag.add,Tag.add,Tag.mean_const hv hL one_pos,
    Tag.mean_const hv hL one_pos,Tag.mean_const hv hL one_pos] at h
  rw [Tag.scale]
  exact h

theorem finite (hv : IsRepulsive v) (hL : 0 < L) (hk : 0 < k) (hm : 0 < P.card)
    (hη : 0 < η) (hc : 1 ≤ c) (h₁ : cost η ≤ c) (h₂ : cost η ^ 2 ≤ c)
    (hB : B ≤ k) (hf : Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (hp : 1 ≤ ε^2 * P.card) (t : ℝ) :
    P.card * tagMean v L 1 n (fun j => f (j/((n+1:ℕ):ℝ))) ≤
      ((Fintype.card (Palette L (width η k)):ℝ) + 1 + 16*t +
      (16 * Real.exp (-t) * c^P.card) * (partZ 0 L (n+1) / partZ v L (n+1))) +
      P.card * (primitive f r + expect v L (n:=n+1) (fun π => extraMass π B r) +
        ε + sampleError P k) :=
  (mean_projection hv hL hm hB hf hg hr he hp).trans
    (add_le_add (average_marks hv hL hk hm hη hc h₁ h₂ hf hg t) le_rfl)

end Bulk.Ribbon
