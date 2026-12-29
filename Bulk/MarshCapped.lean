module

public import Bulk.MarshBill
public import Bulk.MarshWidth

/-! # Exponential moment of the capped packing loss in arbitrarily many balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marsh
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

theorem capped (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4 ≤ H ∧ ∀ A D ε : ℝ, H ≤ A → 0 < D → 0 < ε →
      ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ ∀ d T : ℝ, 0 < d → B*d ≤ 1 → B*d ≤ T → (√T)^3 ≤ θ*d →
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
  obtain ⟨θ,hθ,hθ',hε,hcrit⟩ := thermal he hη hu
  refine ⟨θ,η^2/64,hθ,by positivity,?_⟩
  intro d T hd hd' hT' ht
  obtain ⟨hc,hc'⟩ := hcrit d T hd ht
  have hdT := (le_mul_of_one_le_left hd.le hB).trans hT'
  have hT := hd.trans_le hdT
  have hd₁ := (le_mul_of_one_le_left hd.le hB).trans hd'
  have h₀ := critical_pos
  obtain ⟨k,hk,hk₁,hk₂⟩ := steps hd hT hdT
  let R := A/√d
  have hR : 0 < R := by unfold R;positivity
  have hs : H ≤ R*√d := by rw [show R*√d=A by unfold R;field_simp];exact hA'
  filter_upwards [hl d T hd hd' hT' hc',turns_bound hT (by positivity) hc k,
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
  have hsize := fit hd hT hA₄ he hθ' hε ht hd₁ hk₂ hm
  have ha := show 0 < d*strength v/T by positivity
  exact Reed.mgf hv hL hT hσ (fits h hR b (D*(d*R^3))) (field_val h hR)
    (fun _ => ENNReal.toReal_nonneg) (field_meas _ _ _) hβ ENNReal.ofReal_ne_top ha
    (by linarith : d*strength v/T ≤ 3*(d*strength v/T))
    (by positivity : 0 ≤ C*(m*(d*R^3))) hk hsize (roots_volume hL hR O) hh
    (fun i hi => hj i ((by exact_mod_cast Nat.succ_le_of_lt hi : ((i+1:ℕ):ℝ) ≤ n).trans hn))
    (fun i hi => hg i m R O ((Nat.cast_le.mpr hi).trans hn) hs h)

end Bulk.Marsh
