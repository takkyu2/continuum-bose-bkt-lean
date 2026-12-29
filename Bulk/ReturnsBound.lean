module

public import Bulk.ReturnsRate

/-! # Exponential moment of the capped packing loss in arbitrarily many balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Returns
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open Marsh
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

theorem capped (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A D ε : ℝ, H ≤ A → 0 < D → 0 < ε →
      ∃ d₀ δ : ℝ, 0 < d₀ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ 1 → B*d ≤ T → critical*(√T)^3 ≤ d →
      ∀ᶠ L : ℝ in atTop, ∀ (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → d*b^3 ≤ δ →
        let R := A/√d
        Separated L R O →
        moment v L T (d*strength v/T) (damage L R b (D*(d*R^3)) O) n ≤
          fac (d*strength v/T*(ε*(m*(d*R^3)))) * Surf.Z v L T n := by
  obtain ⟨B,H,C,hB,hH,hC,hl⟩ := outer hv hi
  refine ⟨B,max 4 H,hB,le_max_left _ _,?_⟩
  intro A D ε hA hD he
  obtain ⟨hA₄,hA'⟩ := max_le_iff.mp hA
  have hA₀ := hH.trans_le hA'
  obtain ⟨η,hη,hu,hr⟩ := choose (strength v) C (charge A D) he
  obtain ⟨d₀,h₀,hsmall⟩ := small_ratio (show 0 < ε/2 by positivity)
  refine ⟨d₀,η^2/64,h₀,by positivity,?_⟩
  intro d T hd hd₀ hd' hT' hc
  have hdT := (le_mul_of_one_le_left hd.le hB).trans hT'
  have hT := hd.trans_le hdT
  have h₀ := critical_pos
  obtain ⟨k,hk,hk₁,hk₂⟩ := steps hd hT hdT
  let R := A/√d
  have hR : 0 < R := by unfold R;positivity
  have hs : H ≤ R*√d := by rw [show R*√d=A by unfold R;field_simp];exact hA'
  filter_upwards [hl d T hd hd' hT' hc,turns_bound hT (by positivity) hc k,
    turns_bound hd (by positivity) (le_refl (critical*(√d)^3)) 1,
    Shore.activity hv hi hd hT,eventually_gt_atTop 0] with L hg h₁ h₂ hj hL
  intro n m O b hn hm hb hb'
  change Separated L R O → _
  intro h
  have hσ := screen hL (show 0 < (k:ℝ)*(1/T) by positivity) hb hR
    (width hd hA₄ hk₂) h (ENNReal.ofReal (D*(d*R^3)))
  have hβ : ENNReal.ofReal (1/η)*ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hη.ne',ENNReal.ofReal_one]
  have hx : 64*b^3 ≤ η^2/d := (le_div_iff₀ hd).mpr (by linarith)
  have hp := height hL hd hT hk₁ h₂
  have hh := cost L hi hd hdT hA₀ hC hD hb hη hr hk₂ h₁ hx hp m
  have hsize := fit hd hT hA₄ he (hsmall hd hd₀ hT hc) hk₂ hm
  have ha := show 0 < d*strength v/T by positivity
  have h0 : EmptyTest (Cane.witness L R b (ENNReal.ofReal (D*(d*R^3))) O) := by
    intro q P
    simp [Cane.witness,flag,meetings]
  exact Returns.mgf hv hL hT hσ h0 (fits h hR b (D*(d*R^3))) (field_val h hR)
    (fun _ => ENNReal.toReal_nonneg) (field_meas _ _ _) hβ ENNReal.ofReal_ne_top ha
    (by linarith : d*strength v/T ≤ 3*(d*strength v/T))
    (by positivity : 0 ≤ C*(m*(d*R^3))) hk hsize hh
    (fun i hi => hj i ((by exact_mod_cast Nat.succ_le_of_lt hi : ((i+1:ℕ):ℝ) ≤ n).trans hn))
    (fun i hi => hg i m R O ((Nat.cast_le.mpr hi).trans hn) hs h)


open Fen Shoal

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A ε : ℝ, H ≤ A → 0 < ε →
      ∃ d₀ δ : ℝ, 0 < d₀ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ 1 → B*d ≤ T → critical*(√T)^3 ≤ d →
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
  obtain ⟨d₁,δ,hd₁,hδ,hc⟩ := h A (2*C) (ε/4) ha (by positivity) (by positivity)
  obtain ⟨d₂,hd₂,hsmall⟩ := small_ratio (show 0 < strength v*(ε/4) by positivity)
  refine ⟨min d₁ d₂,δ,by positivity,hδ,?_⟩
  intro d T hd hd₀ hd' ht hcrit
  have h₀ := mul_le_mul_of_nonneg_right (le_max_left B B') hd.le
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right B B') hd.le
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hB)).trans_le (h₀.trans ht)
  filter_upwards [hc d T hd (le_min_iff.mp hd₀).1 (h₀.trans hd') (h₀.trans ht) hcrit,
    h' d T hd (h₁.trans hd') (h₁.trans ht) hcrit,
    eventually_gt_atTop 0] with L hcap hout hL
  intro n m O b hn hm hb hb'
  let R := A/√d
  change Separated L R O → _
  intro hO
  have hA₀ := hH'.trans_le ha'
  have hR : 0 < R := by unfold R;positivity
  have hw : H' ≤ R*√d := by rw [show R*√d = A by unfold R;field_simp];exact ha'
  let x := d*strength v/T*((ε/4)*(d*R^3))
  have hx : 1 ≤ x := by
    have he' : 1 ≤ strength v*(ε/4)*√d/T :=
      (one_le_div hT).mpr (hsmall hd (le_min_iff.mp hd₀).2 hT hcrit)
    refine le_trans he' ?_
    unfold x R
    rw [cubed hd,show d*strength v/T*(ε/4*(A^3/√d)) = strength v*(ε/4)*√d/T * A^3 by
      field_simp; rw [Real.sq_sqrt hd.le]]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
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

end Bulk.Returns
