module

public import Bulk.MastSmall
public import Bulk.MastField

/-! # Joint large-displacement penalty at an arbitrary particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma combine (H y z : ℝ) (Z : ℝ≥0∞) (r k : ℕ) :
    2*((fac (-H))^r * (2*(fac y * (fac (z*((r*k:ℕ):ℝ)) * Z)))) =
      4*(fac (y+(z*k-H)*r) * Z) := by
  have he : (fac (-H))^r = fac ((r:ℝ)*(-H)) := by
    rw [fac,fac,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
  rw [he]
  rw [show y+(z*k-H)*r = (r:ℝ)*(-H) + (y + z*((r*k:ℕ):ℝ)) by push_cast;ring,
    ← fac_mul,← fac_mul]
  ring

lemma finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (hs : 0 ≤ s) (h : Separated L R O) (hk : 0 < k)
    (ht : 16*(k*(1/T)) ≤ R^2) (he : factor (k*(1/T)) s ≤ Real.exp (-H))
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hx : α ≤ x)
    (hp : ∀ a ≤ n, laplace v L T x (Cane.field L R O) a ≤ fac (x*B) * Surf.Z v L T a)
    (hz : ∀ i : ℕ, i+1 ≤ n → Shore.den v L T i / Shore.den v L T (i+1) ≤ Real.exp y)
    (r : ℕ) :
    Tide.trace hv hL hT (Keel.tail (n:=n) α k r (Far L R s O)) ≤
      4*(fac (α*B+(y*k-H)*r)*Surf.Z v L T n) := by
  rcases lt_or_ge n (r*(k+1)) with hn|hn
  · simp [Tide.trace,Lagoon.mean,Keel.empty hn]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hm : r+l ≤ n := by rw [hl,mul_add,mul_one];omega
  have hr := paid (t:=(j+1:ℕ)*(1/T)) (x:=α) hL (by positivity) hR ht hs h ha (Real.exp_pos (-H)).le
    ((mul_le_mul_of_nonneg_left he ha).trans_eq (mul_comm _ _))
  have hh := Hull.bound hv hL hT ha ha' hl (far_meas _ _ _ _) (Marsh.field_meas _ _ _)
    (fun _ => ENNReal.toReal_nonneg) ha hr (by rw [swap_far];exact hr)
  have hp' := small hv hL hT ha hx (hp _ hm)
  have hn' : r*(j+1) ≤ n := by rw [hl,mul_add r (j+1) 1];omega
  have hz' := Shore.den_cap hv hL hT hz n le_rfl (r*(j+1)) hn'
  rw [show n-r*(j+1) = r+l by rw [hl,mul_add r (j+1) 1,mul_one];omega] at hz'
  rw [← combine]
  exact hh.trans (mul_le_mul_right (mul_le_mul_right
    (hp'.trans (mul_le_mul_right (mul_le_mul_right hz' _) _)) _) _)

end Bulk.Mast
