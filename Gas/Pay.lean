module

public import Gas.MeshLinear

/-! # Convert the area estimate to an inequality between two permutation observables -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Planar Phase
variable {k n d : ℕ} [NeZero k] {u B ρ T : ℝ}

theorem capped_nonneg (d j : ℕ) : 0 ≤ capped d j := by unfold capped; positivity

def bill (ρ T B d₀ : ℝ) := B^2 * (2*ρ * d₀) + 2 * (4 * (T+1))

theorem bill_nonneg (hρ : 0 < ρ) (hT : 0 < T) (B : ℝ) (d i : ℕ) :
    0 ≤ bill ρ T B (capped d i) := by unfold bill capped; positivity

theorem charge_point (hd : d ≤ k) (hB : 1 ≤ B) (a u : ℝ) (π : Perm (Fin n))
    (A Y : Fin n → Plane) :
    ∑ f : Vertex k, payment u a d f π A Y ≤
      ENNReal.ofReal (8*Real.pi*|a|) *
        (ENNReal.ofReal (B^2) * (∑ i, Mesh.byLabel d i π A Y) +
          ENNReal.ofReal 2 * (∑ i, penalty k u B i π A Y)) := by
  unfold payment penalty Mesh.byLabel
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => loss_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (loss_bound hB hd a π (boxes k u A) (boxes k u Y))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by unfold capped; positivity) (by unfold expense; positivity),
    ENNReal.ofReal_mul (sq_nonneg B),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => capped_nonneg _ _),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ expense B π (boxes k u A) (boxes k u Y) i from (Real.exp_pos _).le)]

namespace Mesh

variable (t : Mesh)

def priced (ρ B : ℝ) (d n : ℕ) :=
  Tag.z t.v t.L t.T t.m t.j (n := n+1) (fun π => bill ρ t.T B (capped d (orbit π 0).card))

theorem priced_eq (hρ : 0 < ρ) (B : ℝ) (d n : ℕ) :
    t.priced ρ B d n =
      ENNReal.ofReal (B^2) * (ENNReal.ofReal (2*ρ) * t.truncated d n) +
      ENNReal.ofReal 2 * (ENNReal.ofReal (4*(t.T+1)) * t.partition (n+1)) := by
  have hT := t.hT
  unfold priced truncated
  rw [← t.total_const,← t.total_const]
  have he (i : ℕ) : ENNReal.ofReal (bill ρ t.T B (capped d i)) =
      ENNReal.ofReal (B^2) * (ENNReal.ofReal (2*ρ) * ENNReal.ofReal (capped d i)) +
        ENNReal.ofReal 2 * ENNReal.ofReal (4*(t.T+1)) := by
    unfold bill capped
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (sq_nonneg B),ENNReal.ofReal_mul (show 0 ≤ 2*ρ by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  simp only [he]
  rw [t.add _ _ (fun _ => measurable_const),t.scale,t.scale,t.scale,t.total_const,t.total_const,
    Tag.z_const t.hv t.hT]
  rfl

theorem upper (hL : t.L = k*u) (hu : 1 ≤ u) (hL1 : 1 ≤ t.L)
    (hρ : 0 < ρ) (hv : t.v = disk ρ)
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * t.L^2)
    (hB : 1 ≤ B) (hb : cost t.T B * Disk.insertionCost ρ t.T 2 ≤ 1/2)
    (hd : d ≤ k) (a : ℝ) :
    (∑ f : Vertex k, t.total (n+1) (payment u a d f)) ≤
      ENNReal.ofReal (8*Real.pi*|a|) * (ENNReal.ofReal (t.L^2) * t.priced ρ B d n) := by
  rw [← t.sum_total (fun f : Vertex k => payment u a d f) (fun f π => payment_meas ..)]
  refine (t.mono (charge_point hd hB a u)).trans ?_
  rw [t.scale,t.add _ _ (fun _ => by simp only [byLabel,Function.uncurry]; exact measurable_const),t.scale,t.everyone,t.scale,
    t.sum_total (fun i => penalty k u B i) (fun _ _ => penalty_meas ..),t.priced_eq hρ]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  apply add_le_add
  · have hn := ENNReal.ofReal_le_ofReal hN
    rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity)] at hn
    exact (mul_le_mul_right (mul_le_mul_left hn _) _).trans_eq (by ring)
  · exact (mul_le_mul_right (t.expense_bound hL hu hL1 hρ hv hN hb) _).trans_eq (by ring)

end Mesh
end BoseGas2D.Gas.Seam
