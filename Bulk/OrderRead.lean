module

public import Bulk.OrderApprox

/-! # Reading bounded Lipschitz tests on the ranked empirical distribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (flat flat_unit iid iid_unit)

structure Test (F : (ℕ → ℝ) → ℝ) (c : ℝ) : Prop where
  rate : 0 ≤ c
  value : ∀ {f : ℕ → ℝ}, Profile f → 0 ≤ F f ∧ F f ≤ 1
  lip : ∀ {f g : ℕ → ℝ}, Profile f → Profile g → |F f - F g| ≤ c * gap f g

def read (F : (ℕ → ℝ) → ℝ) (J : Type) [Fintype J] : Ewens.RelationTest J :=
  fun R => F (rank (mass (blockOf R)))

def uniform (k : ℕ) (F : (ℕ → ℝ) → ℝ) :=
  avg (flat (Perm (Fin k))) fun σ => F (ranked σ)

lemma Test.bounded (hF : Test F c) (J : Type) [Fintype J] : Ewens.Bounded (read F J) :=
  fun R => hF.value (cell_mass (blockOf R)).sorted

lemma read_uniform (k : ℕ) (F : (ℕ → ℝ) → ℝ) :
    Ewens.reference (read F (Fin k)) = uniform k F := by
  simp only [Ewens.reference,read,ranked_relation,uniform]

lemma difference {α : Type} [Fintype α] {p : α → ℝ} (hp : UnitLaw p)
    {f g : α → ℝ} (h : ∀ i, |x - f i| ≤ g i) :
    |x - avg p f| ≤ avg p g := by
  have h1 := hp.mono fun i => (abs_le.mp (h i)).2
  have h2 := hp.mono (f:=fun i => f i - x) (g:=g) fun i => by linarith [(abs_le.mp (h i)).1]
  rw [avg_sub,hp.const] at h1 h2
  exact abs_le.mpr ⟨by linarith,h1⟩

lemma empirical_test [Fintype ι] [Nonempty ι] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hF : Test F 1) (hd : 0 < δ) (hk : (Fintype.card J:ℝ)⁻¹ ≤ δ^3) (π : Perm ι) :
    |F (ranked π) - Ewens.expectation (flat ι) (read F J) π| ≤
      δ + 2 * short (orbit π) δ := by
  refine le_trans (difference (iid_unit J (flat_unit ι)) ?_) (sample_error J hd hk (orbit π))
  intro s
  change |F (ranked π) - F (rank (mass (blockOf (fun a b => π.SameCycle (s a) (s b)))))| ≤ _
  rw [ranked_sample,ranked]
  exact (hF.lip (cell_mass _).sorted (cell_mass _).sorted).trans_eq (one_mul _)

end Bulk.PD
