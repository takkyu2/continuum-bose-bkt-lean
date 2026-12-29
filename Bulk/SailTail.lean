module

public import Bulk.SailMeas

/-! # A simultaneous tail bound for the two sets of physical endpoints -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}
open Shoal Tide Cove Basin MeasureTheory Filter Topology
variable {L R d T u c : ℝ} {O : Fin m → Space} {P : Vec Space n} {ρ : Perm (Fin n)}
    {v : Space → ℝ≥0∞} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma fee_le (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2)
    (L R b x : ℝ) (O : Fin m → Space) (ρ : Perm (Fin n)) (P : Vec Space n) :
    fee L R b (x*α/8) α O k ρ P ≤ fac (-(x*α/8))*2 + miss L R b x O k ρ P := by
  unfold fee miss
  split
  · rename_i h
    have hh := choose_endpoints h ha ha' hk (x*α/8)
    rw [show x*α/8-x*α/4 = -(x*α/8) by ring,mul_comm (2:ℝ) (Real.exp _)] at hh
    rw [add_zero]
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hh'
    simpa [fac] using hh'
  exact le_add_left ((ENNReal.ofReal_le_ofReal ((law ha ha').chance_le _)).trans_eq
    ENNReal.ofReal_one)

lemma two_sides (ha : 0 ≤ α) (ha' : α ≤ 1) (hk : k*α ≤ 1/2)
    (hp : Tide.trace hv hL hT (miss (n:=n) L R b x O k) ≤ fac (-y)*Surf.Z v L T n) :
    Tide.trace hv hL hT (fee (n:=n) L R b (x*α/8) α O k) ≤
      (2*fac (-(x*α/8))+fac (-y))*Surf.Z v L T n := by
  have hh := pay (U:=fun _ => 2) hv hL hT measurable_const (fee_le (n:=n) ha ha' hk L R b x O)
  have he : Pond.mass v L (1/T) (fun _ : Vec Space n => 2) = 2*Surf.Z v L T n :=
    Reef.stop_branch hv hL hT n 2
  rw [he,mul_left_comm,← mul_assoc] at hh
  rw [add_mul]
  exact hh.trans (add_le_add le_rfl hp)

theorem selection (hv : IsRepulsive v) (hi : 0 < strength v) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B d₀ θ ζ A u c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧
      ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d →
      16*(d*strength v/T)*k ≤ C + Real.log k →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m : ℕ) (O : Fin m → Space) (b α : ℝ),
        d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 2*(A/√d) → d*b^3 ≤ ζ →
        Cane.Separated L (A/√d) O → (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
        0 ≤ α → α ≤ 1 → k*α ≤ 1/2 →
        let x := target m u d
        Tide.trace hv hL hT (fee (n:=n) L (A/√d) b (x*α/8) α O k) ≤
          (2*fac (-(x*α/8))+fac (-(c*(d/T)*x)))*Surf.Z v L T n := by
  obtain ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,h⟩ := Tide.bound hv hi hC
  refine ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,?_⟩
  intro d T k hd hd' ht ht' hk
  filter_upwards [h d T k hd hd' ht ht' hk] with L hl
  intro hL hT n m O b α hn hn' hm hb hb' hζ' he hO ha ha' hk'
  exact two_sides ha ha' hk' (hl hL hT n m O b hn hn' hm hb hb' hζ' he hO)

end Bulk.Sail
