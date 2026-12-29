module

public import Bulk.DockEstimate
public import Bulk.DockUtils

/-! # Separated pairs of endpoints with an arbitrarily small relative displacement -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d →
      d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → 0 < k → k*(1/T)*d ≤ δ →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
        Separated L (2*(A/√d)) O → (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
        Tide.trace hv hL hT (lost (n:=n) L (A/√d) b (s/√d) (x*(m/√d)) O k) ≤
          fac (-(c*Pier.size m d T))*Surf.Z v L T n := by
  obtain ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,hL⟩ :=
    Tide.bound hv hi (by positivity : 0 ≤ 16*strength v)
  obtain ⟨B₁,H₁,hB₁,_,hP⟩ := Fen.bound hv hi
  obtain ⟨B₂,H₂,hB₂,_,hE⟩ := Pier.bound hv hi
  let J := max A (max H₁ H₂)
  let x := min (u/3) 1
  let a := speed (strength v) c u x
  have hj : A ≤ J := le_max_left _ _
  have hj₁ : H₁ ≤ J := le_max_of_le_right (le_max_left _ _)
  have hj₂ : H₂ ≤ J := le_max_of_le_right (le_max_right _ _)
  have hJ : 0 < J := by linarith
  have hx : 0 < x := by unfold x;positivity
  have ha : 0 < a := by unfold a speed;positivity
  obtain ⟨θ₁,ζ₁,hθ₁,hζ₁,hp⟩ := hP (2*J) (x/(2*(2*J)^3)) (by linarith) (by positivity)
  let B' := max B (max B₁ B₂)
  have hB' : 1 ≤ B' := hB.trans (le_max_left _ _)
  have hB₀ : 0 < B' := zero_lt_one.trans_le hB'
  have hz := critical_pos
  let θ' := min (min θ θ₁) (min (1/critical) (min 1 ((strength v*(a/3*1/2/strength v))^2)))
  refine ⟨B',min D (1/B'),θ',min ζ ζ₁,J,x,a,hB',by positivity,by unfold θ';positivity,
    by positivity,hA.trans hj,hx,ha,?_⟩
  intro s hs hs'
  obtain ⟨δ,hδ,hδ',he⟩ := hE J s x hj₂ hs hx (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro d T k hd hd' ht ht' hk hk'
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hd₃ : B'*d ≤ 1 := (mul_comm _ _).le.trans ((le_div_iff₀ hB₀).mp hd₂)
  have hd₄ := (le_mul_of_one_le_left hd.le hB').trans hd₃
  have ht₀ := mul_le_mul_of_nonneg_right (show B ≤ B' from le_max_left _ _) hd.le
  have ht₁ := mul_le_mul_of_nonneg_right (show B₁ ≤ B' from le_max_of_le_right (le_max_left _ _)) hd.le
  have ht₂ := mul_le_mul_of_nonneg_right (show B₂ ≤ B' from le_max_of_le_right (le_max_right _ _)) hd.le
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_refl θ')
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  obtain ⟨h₇,h₈⟩ := le_min_iff.mp h₆
  have hcr : critical*(√T)^3 ≤ d := by
    refine (mul_le_mul_of_nonneg_left ht' hz.le).trans ?_
    rw [← mul_assoc,mul_comm critical]
    exact mul_le_of_le_one_left hd.le ((le_div_iff₀ hz).mp h₅)
  filter_upwards [hL d T k hd hd₁ (ht₀.trans ht) (ht'.trans (mul_le_mul_of_nonneg_right h₃ hd.le))
    (log_bound hi hk (hk'.trans hδ')), hp d T hd (ht₁.trans hd₃) (ht₁.trans ht)
      (ht'.trans (mul_le_mul_of_nonneg_right h₄ hd.le)),he d T hd (ht₂.trans hd₃) (ht₂.trans ht) hcr]
    with L hl hpack hfar
  intro hl' hT n m O b hn hn' hm hb hb' hb₃ h hO
  have h₉ := div_le_div_of_nonneg_right hj (Real.sqrt_nonneg d)
  have hr := div_le_div_of_nonneg_right (by linarith : 1 ≤ A) (Real.sqrt_nonneg d)
  have ha' : 0 < A/√d := by
    have : 0 < A := by linarith
    positivity
  have hsmall := shrinks h (by linarith : A/√d ≤ 2*(J/√d))
  have hlong := hl hl' hT n m O b hn hn' hm hb (by linarith) (le_min_iff.mp hb₃).1 hsmall
    (fun i => Set.Subset.trans (Metric.ball_subset_ball h₉) (hO i))
  have hg := hpack n m O b hn' hm hb (le_min_iff.mp hb₃).2
  dsimp only at hg
  rw [show 2*J/√d = 2*(J/√d) by ring] at hg
  exact estimate hv hi hd hl' hT hJ h₉ (by linarith) (by linarith) hx
    (by linarith [show x ≤ u/3 from min_le_left _ _]) h
    (large hd hT hi hd₄ hm ha ht' h₇ h₈) (hg h) hlong
    (hfar hl' hT n m k O hn' (shrinks h (by linarith)) hk hk')

end Bulk.Dock
