module

public import Bulk.CutTest
public import Bulk.CutFunctions
public import Bulk.HalfUpper
public import Bulk.TagMax

/-! # Bounds on expectations of the normalized tagged length in the joint dilute limit -/

@[expose] public section
noncomputable section
open Equiv Finset
open scoped ENNReal
namespace Bulk.Half
open BoseGas2D.Gas (orbit)

lemma mean_full {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (n : ℕ) {f : ℝ → ℝ} (hf : Probe f) :
    boseMean v L T (n+1) (fun π _ => fullProbe f π) =
      ((n+1:ℕ):ℝ) * tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ))) := by
  let g (k : ℕ) := if k ≤ n+1 then f (k/((n+1:ℕ):ℝ)) else 0
  have hg (k) : 0 ≤ g k := by
    dsimp [g]
    split
    · exact hf.nonnegative (by positivity) ((div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr (by assumption)))
    exact le_rfl
  have he (π : Perm (Fin (n+1))) (i) :
      g (orbit π i).card = f ((orbit π i).card / ((n+1:ℕ):ℝ)) :=
    ite_eq_left (by simpa using card_le_univ (orbit π i))
  have h := Tag.all_labels (n:=n) hv hL hT hg
  unfold tagMean at h
  simp_rw [he] at h
  exact h

theorem convex_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    ∀ f : ℝ → ℝ, f 0 = 0 →
      (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ f y - f x ∧ f y - f x ≤ y-x) →
      ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t) →
      tagMean v L T n (fun k => f (k/((n+1:ℕ):ℝ))) ≤ (∫ t in (0:ℝ)..1, f t) + ε := by
  obtain ⟨R,hR,h⟩ := uniform_test hε
  refine ⟨R,hR,fun v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' f h₀ hsl hc => ?_⟩
  have hf : Probe f := ⟨h₀,fun {x y} => hsl x y⟩
  have hh := (h v D L T n hv hd hl ht h₁ h₂ h₃ hn hn').2 _ _ _ (probe_estimate n hf hc)
  rw [Nat.cast_one,one_mul,mean_full hv hl ht n hf] at hh
  apply le_of_mul_le_mul_left _ (show 0 < ((n+1:ℕ):ℝ) by positivity)
  linarith [mul_pos hε (show 0 < ((n+1:ℕ):ℝ) by positivity)]

theorem moments (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    tagMean v L T n (fun j => ((j:ℝ)/((n+1:ℕ):ℝ))^k) ≤ 1/((k:ℝ)+1)+ε := by
  have hp : (0:ℝ) < (k:ℝ)⁻¹ := by positivity
  obtain ⟨R,hR,h⟩ := convex_upper (mul_pos hp hε)
  refine ⟨R,hR,fun v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' => ?_⟩
  have hf := power_probe hk
  have hx := h v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' _ hf.zero
    (fun _ _ => hf.slope) (power_convex k)
  rw [power_integral,← mul_add] at hx
  unfold tagMean powerTest at hx
  rw [Tag.scale] at hx
  exact le_of_mul_le_mul_left hx hp

theorem excess_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
    tagMean v L T n (fun k => max 0 ((k:ℝ)/((n+1:ℕ):ℝ)-z)) ≤ (1-z)^2/2+ε := by
  obtain ⟨R,hR,h⟩ := convex_upper hε
  refine ⟨R,hR,fun v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' z hz hz' => ?_⟩
  have hf := excess_probe hz
  have hx := h v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' _ hf.zero
    (fun _ _ => hf.slope) (excess_convex z)
  rw [excess_integral hz hz'] at hx
  exact hx

end Bulk.Half
