module

public import Bulk.ColdRigid
public import Bulk.ColdTorque
public import Bulk.PackingPhysical

/-! # One box threshold for simultaneous order uniformly over the entire cold window -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory
open scoped ENNReal

theorem fixed_boxes {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a c u : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < c ∧ 0 < u ∧
    ∀ H : ℝ, 0 < H → ∃ K : ℝ, 0 < K ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∀ (L : ℝ) (n : ℕ), K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      orderBounds v d L T n (a/2) c u ∧
      ∀ z, a/2 * ‖z‖ ^ 2 ≤ stiffness v L T (n+1) z ∧
        ∀ θ, (∀ i, |θ*z i| ≤ Real.pi) →
          min (H*Real.sqrt (strength v*d)*L*T) (a*d*L*‖z‖^2*θ^2) ≤
            -T * Real.log ((twistedZ v L T (n+1) z θ).re / (partitionFunction v L T (n+1) 0).re) := by
  obtain ⟨ω,R,hv'⟩ := Dense.portion hv hi
  let I := strength v
  have hI : 0 < I := hi
  have hr : 0 < R/I := div_pos hv'.radius hI
  obtain ⟨M,hM,hm⟩ := hv.bounded
  have hV : 0 < M*I^2 := by positivity
  obtain ⟨D₁,c,L₁,hD₁,hc,hL₁,hγ⟩ := order (A/I) hr hv'.fraction
  obtain ⟨D₂,u,L₂,hD₂,hu,hL₂,hcycles⟩ := packed_cycles (A/I) hV hr hv'.fraction
  obtain ⟨D₃,a,hD₃,ha,htwist⟩ := Vector.cold_rigid (A/I) hr hv'.fraction hV
  obtain ⟨d₀,hd₀,hs⟩ := narrow_physical hv' (max D₁ (max D₂ D₃))
    (lt_max_of_lt_left (one_pos.trans_le hD₁))
  refine ⟨d₀,a,c,u,hd₀,ha,hc,hu,fun H hH => ?_⟩
  obtain ⟨L₃,hL₃,htw⟩ := htwist H hH
  refine ⟨max L₁ (max L₂ L₃),lt_max_of_lt_right (lt_max_of_lt_left hL₂),
    fun d T hd hd' hT ht' L n hL hn hn' => ?_⟩
  let b := √(I*d)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = I*d := Real.sq_sqrt (by positivity)
  let ρ := d/b^3
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hρ₀,_,hnar⟩ := hs d hd hd'
  simp only [max_le_iff] at hρ₀ hL
  obtain ⟨h₁,h₂,h₃⟩ := hρ₀
  obtain ⟨hl₁,hl₂,hl₃⟩ := hL
  have hL0 : 0 < L := pos_of_mul_pos_right (hL₂.trans_le hl₂) hb.le
  have ht : 0 < T/b^2 ∧ T/b^2 ≤ A/I := by
    refine ⟨by positivity,?_⟩
    rw [he,div_le_div_iff₀ (by positivity) hI]
    linarith only [mul_le_mul_of_nonneg_left ht' hI.le]
  have hn₁ : ρ*(b*L)^3 = d*L^3 := by unfold ρ;field_simp
  have hlow : ρ*(b*L)^3/2 ≤ n+1 := by rwa [hn₁]
  have hupp : (n+1:ℝ) ≤ 2*ρ*(b*L)^3 := by rwa [mul_assoc,hn₁,← mul_assoc]
  have hx := Normal.scaled_legal hv hb
  have law := Normal.scaled_law hb v
  have ho := hγ ρ h₁ _ hnar _ ht n (b*L) hl₁ hlow hupp
  have hlow' := Dilate.lower_matrix hb hv hx law hL0 hT (n:=n) (ρ:=d)
    (d:=c) (fun x y => (ho x y).2)
  have htwin := htw ρ h₃ _ hnar (height hm hb he) _ ht n (b*L) hl₃ hlow hupp
  have htw' := torque hb hv hx law hL0 hT (ρ:=d) (S:=H) (a:=a) (n:=n) htwin
  have hcy := hcycles ρ h₂ _ hnar (height hm hb he) _ ht n (b*L) hl₂ hlow hupp
  rw [pairProbability,tagMean,
    Dilate.average hb hv hx law hL0 hT,Dilate.average hb hv hx law hL0 hT,
    Dilate.average hb hv hx law hL0 hT] at hcy
  refine ⟨⟨Tag.partition_pos hv hL0 hT _,fraction_of_cap hv hL0 hT htw',
    fun x y => ⟨(Kernel.density_bounds hv hL0 hT n x y).1,hlow' x y,
      (Kernel.density_bounds hv hL0 hT n x y).2.2⟩,?_,mode_upper hv hL0 hT n,?_,hcy.2⟩,htw'⟩
  · norm_num
    refine le_trans ?_ (mode_lower hv hL0 hT n _ (hlow' 0))
    linarith [mul_le_mul_of_nonneg_left hn' hc.le]
  · norm_num
    exact hcy.1

end Bulk.Gap
