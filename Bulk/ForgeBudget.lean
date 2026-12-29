module

public import Bulk.ForgeTotal
public import Bulk.ForgeExpand

/-! # A degree-independent condition on each interacting string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay (Paths)
open Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}
variable {N : ι → Measure (Paths n j)} {q : ℝ}
variable [Fintype ι] [DecidableEq ι] [∀ i, IsProbabilityMeasure (N i)]
variable {U₀ V₀ : ι → Finset Space}


lemma cost (hv : Measurable v) (g : Guard v C R) (hh : 0 < h) (l : ℕ)
    (G : SimpleGraph ι) (i : ι) (P : Paths n j)
    (hp : ∀ a, Smooth L h B (X a) (Y a) (N a))
    (hx : Includes U₁ (G.neighborFinset i) X) (hy : Includes U₂ (G.neighborFinset i) Y) :
    ENNReal.ofReal (Haven.total ((system hv L hh l n j).net N G) i P) ≤
      ENNReal.ofReal (C*B) * fee L h U₁ U₂ P := by
  let E := system hv L hh l n j
  rw [Haven.total,ENNReal.ofReal_sum_of_nonneg
    (fun a _ => (Haven.strike_bound (E.net N G) i a P).1)]
  refine le_trans (sum_le_sum fun a ha => ?_) (Forge.total hv g hh (fun a _ => hp a) hx hy P l)
  have he : G.Adj i a := by
    change a ∈ G.neighborFinset i at ha
    rwa [SimpleGraph.mem_neighborFinset] at ha
  refine le_trans (lower_integral (fun Q =>
    sub_nonneg.mpr ((E.net N G).wr i P a Q).2) (N a)) (lintegral_mono fun Q => ?_)
  apply ENNReal.ofReal_le_ofReal
  simp only [Energy.net,he,ite_true]
  change 1 - Real.exp (-E.f P Q) ≤ E.f P Q
  linarith [Real.add_one_le_exp (-E.f P Q)]

lemma budget (hv : Measurable v) (g : Guard v C R) (hh : 0 < h) (l : ℕ)
    (G : SimpleGraph ι) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hp : ∀ a, Smooth L h B (X a) (Y a) (N a))
    (hx : ∀ i, Includes (U₀ i) (G.neighborFinset i) X)
    (hy : ∀ i, Includes (V₀ i) (G.neighborFinset i) Y)
    (ht : ∀ i, ∀ᵐ P ∂N i, ENNReal.ofReal (C*B) * fee L h (U₀ i) (V₀ i) P ≤
      ENNReal.ofReal (Activity.allowance q)) :
    Activity.Budget ((system hv L hh l n j).net N G) q 1 (fun _ _ => 0) := by
  have he := (Activity.rare_pos hq one_pos).le
  refine ⟨hq,hq',one_pos,?_,fun _ => integrable_const _,fun _ _ => le_rfl,
    fun _ _ => by norm_num,fun _ => by simpa using he,fun _ => by simpa using he,?_⟩
  · intro i x w h y
    change ¬G.Adj i w at h
    simp [Energy.net,h]
  intro i
  filter_upwards [ht i] with P hP
  simp only [mul_zero,add_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (Activity.allowance_pos hq).le).mp
    ((cost hv g hh l G i P hp (hx i) (hy i)).trans hP)

end Bulk.Forge
