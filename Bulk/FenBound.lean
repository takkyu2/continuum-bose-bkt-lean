module

public import Bulk.FenMoment

/-! # Packing all but an arbitrarily small fraction on the interparticle scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fen
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A ε : ℝ, H ≤ A → 0 < ε →
      ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → B*d ≤ 1 → B*d ≤ T → (√T)^3 ≤ θ*d →
      ∀ᶠ L : ℝ in atTop, ∀ (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ δ →
        let R := A/√d
        Separated L R O →
        moment v L T (d*strength v/T/2) (shortage L R b O) n ≤
          fac (d*strength v/T/2*(ε*(m*(d*R^3)))) * Surf.Z v L T n := by
  obtain ⟨B,H,hB,hH,h⟩ := capped hv hi
  obtain ⟨B',H',C,hB',hH',hC,h'⟩ := outer hv hi
  refine ⟨max B B',max H H',le_max_of_le_left hB,le_max_of_le_left hH,?_⟩
  intro A ε hA he
  obtain ⟨ha,ha'⟩ := max_le_iff.mp hA
  obtain ⟨θ,δ,hθ,hδ,hc⟩ := h A (2*C) (ε/4) ha (by positivity) (by positivity)
  have hp := critical_pos
  let θ' := min (min θ 1) (min (1/critical) ((strength v*(ε/4))^2))
  refine ⟨θ',δ,by unfold θ';positivity,hδ,?_⟩
  intro d T hd hd' ht hc'
  have he₁ : θ' ≤ θ := min_le_of_left_le (min_le_left _ _)
  have he₂ : θ' ≤ 1 := min_le_of_left_le (min_le_right _ _)
  have he₃ : θ' ≤ 1/critical := min_le_of_right_le (min_le_left _ _)
  have he₄ : θ' ≤ (strength v*(ε/4))^2 := min_le_of_right_le (min_le_right _ _)
  have h₀ := mul_le_mul_of_nonneg_right (le_max_left B B') hd.le
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right B B') hd.le
  have hd₁ := (le_mul_of_one_le_left hd.le hB).trans (h₀.trans hd')
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le (h₀.trans ht)
  have hcrit : critical*(√T)^3 ≤ d := by
    refine (mul_le_mul_of_nonneg_left hc' hp.le).trans ?_
    rw [← mul_assoc,mul_comm critical]
    exact mul_le_of_le_one_left hd.le ((le_div_iff₀ hp).mp he₃)
  filter_upwards [hc d T hd (h₀.trans hd') (h₀.trans ht)
    (hc'.trans (mul_le_mul_of_nonneg_right he₁ hd.le)),h' d T hd (h₁.trans hd') (h₁.trans ht) hcrit,
    eventually_gt_atTop 0] with L hcap hout hL
  intro n m O b hn hm hb hb'
  let R := A/√d
  change Separated L R O → _
  intro hO
  have hA₀ := hH'.trans_le ha'
  have hR : 0 < R := by unfold R;positivity
  have hw : H' ≤ R*√d := by rw [show R*√d = A by unfold R;field_simp];exact ha'
  let x := d*strength v/T*((ε/4)*(d*R^3))
  have hx : 1 ≤ x := allowance hT hd hi (by positivity) (by linarith) hd₁ hc' he₂ he₄
  have hs := hcap n m O b hn hm hb hb' hO
  have hdmg : moment v L T (d*strength v/T) (damage L R b (2*(C*(d*R^3))) O) n ≤
        fac (m*x)*Surf.Z v L T n := by
    rw [← mul_assoc 2,show m*x=d*strength v/T*(ε/4*(m*(d*R^3))) by unfold x;ring]
    exact hs
  have hz (S : Finset (Fin m)) :
      laplace v L T (2*(d*strength v/T)) (Cane.field L R (selectB O S)) n ≤
        fac (2*(d*strength v/T)*(S.card*(C*(d*R^3))))*Surf.Z v L T n := by
    rw [mul_left_comm (S.card:ℝ) C]
    exact hout n S.card R _ hn hw (smaller hO S)
  refine (add_moment hv hL hT hO hR (by positivity) hz hdmg).trans ?_
  refine (mul_le_mul_left (dominate hx hm) _).trans_eq ?_
  rw [show 2*(m*x)=d*strength v/T/2*(ε*(m*(d*R^3))) by unfold x;ring]

end Bulk.Fen
