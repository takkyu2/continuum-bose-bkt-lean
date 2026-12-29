module

public import Bulk.ReturnsClosed

/-! # The closed terms cost the volume of the contact ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Returns
open Pond
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
open Current
variable {G J : Law n} {α β γ R E : ℝ≥0∞} {A x r₀ : ℝ} {X Y : Space}
variable {W D : Weight}
variable {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}


lemma screened (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L (k*t) f g near witness B H) (h0 : EmptyTest witness) (hw : Regular W U)
    (hu : 1 ≤ U) (hU : U ≠ ∞) (hk : 0 < k) (he : α * β = 1) (ha' : α ≠ ∞)
    (hK : ∀ j ≤ n+k+1, mean L (fun P => probe g P * pay v L t (W j) P) ≤ K) :
    mean L (fun P : Vec Space (n+k+1) =>
      (∑ i, tests f witness i P) * pay v L t (W (n+k+1)) P) ≤
      bill L t k U 1 (B*K) B H K α β := by
  have hR := le_refl (∫⁻ q in cell L, f q)
  have h₁ := closed_bound (n:=n) (k:=k) hv hL ht h h0 hw (fun j hj => hK _ (by omega))
  have h₂ := sweep_bound (V:=0) (n:=n) hv hL ht h hw hk he ha' hR
    (fun j hj => (density_le hv hL ht hw h.outer _).trans (hK _ (by omega)))
  have hm : Measurable (fun q => f q * closed v L t W (witness q) n k q q) := by
    simp only [closed,hop_self,mul_sum,mul_left_comm (f _)]
    exact Finset.measurable_sum _ fun i _ => (joint_mass hv hL ht h hw _).const_mul _
  refine (rooted hv hL ht h hw _).trans ?_
  refine le_trans ?_ (le_trans (mul_le_mul_right (add_le_add h₁ h₂) (U^(k+1))) (le_of_eq ?_))
  · rw [← lintegral_add_left hm,← lintegral_const_mul' _ _ (by finiteness : U^(k+1) ≠ ∞)]
    refine lintegral_mono fun q => ?_
    have hl : Measurable (near q) := h.pair.comp (measurable_const.prodMk measurable_id)
    have hi := Returns.iterate hv hL ht hw (h.hit q) hl hu hU n k q q
    exact (mul_le_mul_right (mul_le_mul_right hi _) _).trans_eq (by ring)
  unfold Pond.bill
  rw [mul_zero,mul_zero]
  ring

open Reed Basin
variable {Y : Score} {psi : Space → ℝ} {M' : ℝ}

lemma score_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Screen L (k*(1/T)) f g near witness B H) (h0 : EmptyTest witness) (hy : Fits Y f witness)
    (he : α*β = 1) (hα : α ≠ ∞) (ha : 0 < a) (hx : a ≤ x)
    (hk : 0 < k) (hA : (k:ℝ) ≤ A)
    (hc : bill L (1/T) k (fac (x+a)) 1 (B*K) B H K α β ≤ ENNReal.ofReal A)
    (hV : ∀ j ≤ n, mass v L (1/T) (shift x a Y j) ≤ V)
    (hK : ∀ j ≤ n, mean L (fun P => probe g P * pay v L (1/T) (shift x a Y j) P) ≤ K*V) :
    mean L (fun P => ENNReal.ofReal (Y n P) * pay v L (1/T) (shift x a Y n) P) ≤
      ENNReal.ofReal A * V := by
  have hw := shift_reg hy ha.le hx
  by_cases hn : n ≤ k
  · exact (small_count hv hL (one_div_pos.mpr hT) hy ((Nat.cast_le.mpr hn).trans hA)
      (hw.meas _)).trans (mul_le_mul_right (hV n le_rfl) _)
  obtain ⟨j,rfl⟩ : ∃ j, n = j+k+1 := ⟨n-k-1,by omega⟩
  have hu : 1 ≤ fac (x+a) := by rw [← fac_zero,fac_le];linarith
  have hh := Returns.screened (n:=j) hv hL (one_div_pos.mpr hT) h h0 hw hu (fac_fin _)
    hk he hα hK
  rw [← mul_assoc B,show bill L (1/T) k (fac (x+a)) 1 (B*K*V) B H (K*V) α β =
    bill L (1/T) k (fac (x+a)) 1 (B*K) B H K α β * V by unfold Pond.bill;ring] at hh
  exact le_trans (mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left (hy.roots P) _) _)
    (hh.trans (mul_le_mul_left hc _))

theorem mgf (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Screen L (k*(1/T)) f g near witness B H) (h0 : EmptyTest witness) (hy : Fits Y f witness)
    (hψ : ∀ p, g p = ENNReal.ofReal (psi p)) (hp : ∀ p, 0 ≤ psi p) (hm : Measurable psi)
    (he : α*β = 1) (hα : α ≠ ∞) (ha : 0 < a) (hx : a ≤ x) (hM : 0 ≤ M')
    (hk : 0 < k) (hA : (k:ℝ) ≤ A)
    (hc : bill L (1/T) k (fac (x+a)) 1 (B*ENNReal.ofReal (2*M')) B H (ENNReal.ofReal (2*M')) α β ≤ ENNReal.ofReal A)
    (hj : ∀ j < n, Shore.den v L T j / Shore.den v L T (j+1) ≤ Real.exp x)
    (hz : ∀ j ≤ n, laplace v L T (2*a) psi j ≤ fac (2*a*M')*Surf.Z v L T j) :
    moment v L T a Y n ≤ fac (a*A)*Surf.Z v L T n := by
  obtain ⟨m,hm₀,hmax⟩ := Finset.exists_max_image (range (n+1))
    (fun j => mass v L (1/T) (shift x a Y j)) (nonempty_range_iff.mpr (by omega))
  have hmn := Nat.le_of_lt_succ (mem_range.mp hm₀)
  have hb (j) (hj' : j ≤ n) := hmax j (mem_range.mpr (by omega))
  have hs := Returns.score_bound (n:=m) hv hL hT h h0 hy he hα ha hx hk hA hc
    (fun j hj' => hb _ (hj'.trans hmn)) (fun j hj' =>
      (Reed.average hv hL hT h hy hψ hp hm ha hx hM (hz _ (hj'.trans hmn))).trans
        (mul_le_mul_right (hb j (hj'.trans hmn)) _))
  have hh := (hb n le_rfl).trans (refund hv hL hT hy ha.le hx (le_trans (by positivity) hA) hs)
  have hp' := base_max hv hL hT hj (fun _ => 0) m hmn
  rw [base_eq hv hL hT] at hp'
  rw [moment_eq] at hh
  apply (ENNReal.mul_le_mul_iff_right (fac_pos (n*x)).ne' (fac_fin _)).mp
  rw [mul_left_comm (fac (n*x))]
  exact hh.trans (mul_le_mul_right hp' _)

end Bulk.Returns
