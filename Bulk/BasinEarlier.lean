module

public import Bulk.BasinCap

/-! # Controlling lower particle numbers at the maximizer -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

variable {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}

lemma preceding (w : Winner x a N (n+1) Y) : Y n ≤ fac x * Y (n+1) := by
  apply (ENNReal.mul_le_mul_iff_right (fac_pos (n*x)).ne' (fac_fin _)).mp
  rw [← mul_assoc,fac_mul,show (n:ℝ)*x+x = ((n+1:ℕ):ℝ)*x by push_cast;ring]
  exact w.limit (by omega)

lemma earlier (w : Winner x a N (n+1+1) (total v L t W)) (hW : Measurable W)
    (hu : ∀ p, W p ≤ 1) (hl : ∀ p, 1 ≤ fac a * W p)
    (hc : Cap hv hL ht x s M) :
    AtMost v L t s W n (M*(fac (2*x)*total v L t W (n+1+1))) := by
  obtain ⟨h₁,h₂⟩ := boosted w hu hl
  have hh := hc _ (boost_meas x hW) h₁ h₂ n (fac ((n+1+1:ℕ)*x)*total v L t W (n+1+1))
    (fun j hj => by rw [total_boost]; exact w.limit (by omega))
  have he := atMost_of_load hv hL ht (boost_meas x hW) h₁ hh
  intro o
  have hm := he o
  simp only [den_boost,mul_left_comm (disk _ _ _ _) (fac _),
    lintegral_const_mul' _ _ (fac_fin _)] at hm
  apply (ENNReal.mul_le_mul_iff_right (fac_pos (n*x)).ne' (fac_fin _)).mp
  refine hm.trans_eq ?_
  rw [mul_left_comm (fac _),← mul_assoc (fac _),fac_mul]
  rw [show (n:ℝ)*x + 2*x = ((n+1+1:ℕ):ℝ)*x by push_cast;ring]

lemma get_winner (w : Slab x a N Z) (hu : ∀ j, Y j ≤ Z j) (hl : fac (-(a*N))*Z N ≤ Y N)
    (hN : 4 ≤ N) (hk : 2*k ≤ N) :
    ∃ n, Winner x a N (n+1+1) Y ∧ n+1+1+k ≤ 2*N := by
  obtain ⟨m,hm,hh⟩ := exists_max_image (range (2*N+1)) (paid x a N Y)
    (nonempty_range_iff.mpr (by omega))
  have hw : Winner x a N m Y :=
    ⟨w.positive,w.order,Nat.le_of_lt_succ (mem_range.mp hm),
      fun j hj => hh j (mem_range.mpr (by omega))⟩
  obtain ⟨hn,hc⟩ := hw.range w hu hl hN hk
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1+1 := ⟨m-2,by omega⟩
  exact ⟨n,hw,hc⟩

end Bulk.Basin
