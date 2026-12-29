module

public import Bulk.FirthPacking

/-! # The scale of the common exponential rate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}

open Tide (miss target trace)
open Fen (shortage)


lemma depth (ρ K : ℝ) :
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ m : ℕ, 0 < m → K ≤ size m P.d P.T := by
  filter_upwards [(Cape.large ρ).eventually (eventually_ge_atTop K)] with P h m hm
  have hd := P.pos
  have he : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine h.trans ?_
  rw [size,← mul_div_assoc,show P.d/P.T=P.ratio by
    unfold Channel.Scale.ratio Channel.Scale.time;ring]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right P.ratio_pos.le he) (by positivity)

lemma cheap (ρ : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ P : Scale ρ in dilute ρ, B*P.d ≤ 1 ∧ B*P.d ≤ P.T := by
  have hB' := one_pos.trans_le hB
  filter_upwards [(Channel.small_d ρ).eventually (ge_mem_nhds (by positivity : 0 < 1/B)),
    (Channel.small_u ρ).eventually (ge_mem_nhds (by positivity : 0 < 1/B))] with P hd hu
  rw [le_div_iff₀ hB',mul_comm] at hd hu
  rw [Channel.Scale.ratio,Channel.Scale.time,← mul_assoc,← mul_div_assoc,mul_one,
    div_le_one P.hot] at hu
  exact ⟨hd,hu⟩

lemma funds (ρ : ℝ) (hi : 0 < strength v) (hα : 0 < α) (hx : 0 < x) (D : ℝ) :
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ m : ℕ, 0 < m →
    1 ≤ (P.d*strength v/P.T)*(x*(m/√P.d)) ∧
    3+7*D ≤ (x*α/16)*size m P.d P.T := by
  filter_upwards [depth ρ (1/(strength v*x)),depth ρ ((3+7*D)/(x*α/16))] with P h₁ h₂ m hm
  have hs := (div_le_iff₀ (by positivity : 0 < strength v*x)).mp (h₁ m hm)
  refine ⟨hs.trans_eq (by unfold size;ring),?_⟩
  rw [mul_comm (x*α/16)]
  exact (div_le_iff₀ (by positivity)).mp (h₂ m hm)

lemma finish (hv : IsRepulsive v) (hL : 0 < L) (P : Scale ρ) (hi : 0 < strength v)
    (hA : 0 < A) (hO : Separated L (A/√P.d) O) (hb : b ≤ 2*(A/√P.d))
    (hD : 0 ≤ D) (hx : 0 < x) (hi' : α ≤ strength v)
    (hs : 3+7*D ≤ (x*α/16)*size m P.d P.T)
    (hp : Reed.moment v L P.T (P.d*strength v/P.T/2) (shortage L (A/√P.d) b O) n ≤
      fac (P.d*strength v/P.T/2*(x/(4*A^3)*(m*(P.d*(A/√P.d)^3)))) * Surf.Z v L P.T n)
    (hl : trace hv hL P.hot (loss (n:=n) L (A/√P.d) (x*(m/√P.d)) O q) ≤
      (2+7*ENNReal.ofReal D)*(fac (-(x*α/8*size m P.d P.T))*Surf.Z v L P.T n)) :
    trace hv hL P.hot (miss (n:=n) L (A/√P.d) b (target m (x/2) P.d) O q) ≤
      fac (-((α/8)*(P.d/P.T)*target m (x/2) P.d))*Surf.Z v L P.T n := by
  have hd := P.pos
  have ht := P.hot
  rw [Porch.units hd,show x/(4*A^3)*(A^3*(m/√P.d)) = x*(m/√P.d)/4 by field_simp] at hp
  have hh := packing hv hL P.hot hO (by positivity) hb (by positivity) hp q
  rw [show α/8*(P.d/P.T)*target m (x/2) P.d = x*α/16*size m P.d P.T by
    unfold target size;ring,show target m (x/2) P.d = x*(m/√P.d)/2 by unfold target;ring]
  rw [show x*α/8*size m P.d P.T = 2*(x*α/16*size m P.d P.T) by ring] at hl
  refine absorb hD hs (hh.trans (add_le_add (mul_le_mul_left (fac_le.mpr ?_) _) hl))
  have hsize : 0 ≤ size m P.d P.T := by unfold size; positivity
  have he := mul_le_mul_of_nonneg_right hi' (mul_nonneg hx.le hsize)
  simp only [size,div_eq_mul_inv] at he ⊢
  linarith only [he]

end Bulk.Firth
