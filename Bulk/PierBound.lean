module

public import Bulk.PierReal

/-! # A uniform estimate on actual long-cycle displacements with no auxiliary marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pier
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}

def size (m : ℕ) (d T : ℝ) := d/T*(m/√d)

lemma small (hi : 0 < strength v)
    (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hd : 0 < d) (hx' : x ≤ 1)
    (ha : d*strength v/T ≤ 1) (hk : k*(d*strength v/T) ≤ 1/2)
    (hh : Tide.trace hv hL hT (Keel.tail (n:=n) (d*strength v/T) k
      ⌈(x*(m/√d))*(d*strength v/T)/8⌉₊ F) ≤
      4*(fac (-(d*strength v/T*m/√d))*Surf.Z v L T n)) :
    Tide.trace hv hL hT (many (n:=n) k F (x*(m/√d))) ≤
      5*(fac (-(x*strength v/8*size m d T))*Surf.Z v L T n) := by
  have ht := Tide.pay (U:=fun _ => 1) hv hL hT measurable_const
    (remove (n:=n) (by positivity) ha hk F (x*(m/√d)))
  have hz : Pond.mass v L (1/T) (fun _ : Vec Space n => 1) = Surf.Z v L T n :=
    (Reef.stop_branch hv hL hT n 1).trans (one_mul _)
  have he : (x*(m/√d))*(d*strength v/T)/8 = x*strength v/8*size m d T := by unfold size;ring
  rw [hz,he] at ht
  rw [he] at hh
  have hb : x*strength v/8*size m d T ≤ d*strength v/T*m/√d := by
    rw [← he,show (x*(m/√d))*(d*strength v/T)/8 = (x/8)*(d*strength v/T*m/√d) by ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  refine ht.trans ((add_le_add le_rfl (hh.trans (mul_le_mul_right
    (mul_le_mul_left (fac_le.mpr (neg_le_neg hb)) _) _))).trans_eq ?_)
  ring

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b H : ℝ, 1 ≤ b ∧ 0 < H ∧ ∀ A s x : ℝ, H ≤ A → 0 < s → 0 < x → x ≤ 1 →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m k : ℕ)
        (O : Fin m → Space), (n:ℝ) ≤ d*L^3 → Separated L (A/√d) O →
      0 < k → k*(1/T)*d ≤ δ →
      Tide.trace hv hL hT (many (n:=n) k (Far L (A/√d) (s/√d) O) (x*(m/√d))) ≤
        5*(fac (-(x*strength v/8*size m d T))*Surf.Z v L T n) := by
  obtain ⟨b,H,hb,hH,h⟩ := Mast.bound hv hi
  refine ⟨max b (strength v),H,hb.trans (le_max_left _ _),hH,?_⟩
  intro A s x ha hs hx hx'
  obtain ⟨δ,hδ,hδ',h⟩ := h A s (x/8) ha hs (by positivity)
  refine ⟨min δ ((1/2)/strength v),by positivity,(min_le_left _ _).trans hδ',?_⟩
  intro d T hd hd' ht hcr
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left b (strength v)) hd.le
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right b (strength v)) hd.le
  filter_upwards [h d T hd (h₁.trans hd') (h₁.trans ht) hcr] with L he
  intro hL hT n m k O hn hO hk hk'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hk'
  have h₅ : d*strength v/T ≤ 1 := (div_le_one hT).mpr ((mul_comm _ _).le.trans (h₂.trans ht))
  have h₆ : k*(d*strength v/T) ≤ 1/2 := by
    rw [show k*(d*strength v/T) = k*(1/T)*d*strength v by ring]
    exact (le_div_iff₀ hi).mp h₄
  refine small hi hv hL hT hd hx' h₅ h₆ (he hL hT n m k _ O _ hn hO hk h₃
    (by positivity) h₅ (by linarith [show 0 < d*strength v/T by positivity]) ?_)
  rw [show x/8*(d*strength v/T*m/√d) = x*(m/√d)*(d*strength v/T)/8 by ring]
  exact Nat.le_ceil _

end Bulk.Pier
