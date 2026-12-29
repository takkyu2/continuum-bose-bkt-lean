module

public import Bulk.CutEstimate
public import Bulk.CutBalance
public import Bulk.CutLocal

/-! # A local split pays for a test of the global cycle lengths -/

@[expose] public section
noncomputable section
open Equiv Finset
open scoped ENNReal
namespace Bulk.Half
open BoseGas2D.Gas (orbit)
variable {n : ℕ}

set_option maxHeartbeats 600000 in
lemma of_score {F : Perm (Fin (n+1)) → ℝ} {a : ℝ}
    (hF : ∀ π, 0 ≤ F π) (ha : 0 ≤ a)
    (hs : ∀ {V : Type} [Fintype V] [DecidableEq V] (v : Fin (n+1) → V),
      ∃ H : Perm (Fin (n+1)) → Fin (n+1) → Fin (n+1) → ℝ, (∀ π i j, 0 ≤ H π i j ∧ H π i j ≤ 1) ∧
        ∀ π, F π + reverseScore v H π ≤ a + Fintype.card V + score v H π) :
    Estimate F 1 a := by
  refine ⟨hF,ha,?_⟩
  intro V _ _ v w D hd he
  obtain ⟨H,hH,h⟩ := hs v
  by_cases hu : ∃ i π, D i π = ⊤
  · obtain ⟨i,π,hπ⟩ := hu
    have htop : ∑ i, ∑ π, D i π = ⊤ :=
      top_unique (hπ.ge.trans ((single_le_sum (f:=D i) (fun _ _ => bot_le) (mem_univ π)).trans
      (single_le_sum (f:=fun a => ∑ p, D a p) (fun _ _ => bot_le) (mem_univ i))))
    simp [htop]
  push Not at hu
  have hw (π) : w π ≠ ⊤ := ne_top_of_le_ne_top (hu 0 π) (hd 0 π)
  have he' (i j) (e : v i = v j) (e' : i ≠ j) (π) :
      4 * (w π).toReal ≤ (w (π * swap i j)).toReal + 2 * (D i π).toReal + (D j π).toReal := by
    have h₁ := hw (π * swap i j)
    have h₂ := hu i π
    have h₃ := hu j π
    have hg := ENNReal.toReal_mono (by finiteness) (he i j e e' π)
    simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] using hg
  have hp := pay v F a H hH h (fun π => (w π).toReal) (fun i π => (D i π).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun i π => ENNReal.toReal_mono (hu i π) (hd i π)) he'
  rw [Fintype.card_fin] at hp
  have hu' := ENNReal.ofReal_le_ofReal hp
  have hs₀ : 0 ≤ ∑ π, F π * (w π).toReal :=
    sum_nonneg fun π _ => mul_nonneg (hF π) ENNReal.toReal_nonneg
  simpa (disch := first | exact hF _ | exact hs₀ | positivity) only [ENNReal.ofReal_add,
    ENNReal.ofReal_mul,ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal (hw _),
    ENNReal.ofReal_toReal (hu _ _),ENNReal.ofReal_sum_of_nonneg
      (fun π _ => mul_nonneg (hF π) ENNReal.toReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
    Nat.cast_one,one_mul] using hu'

variable {f : ℝ → ℝ}

def fullProbe (f : ℝ → ℝ) (π : Perm (Fin (n+1))) :=
  ∑ i, f (((orbit π i).card:ℝ)/((n+1:ℕ):ℝ))

lemma probe_estimate (n : ℕ) (hf : Probe f)
    (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    Estimate (n:=n) (fullProbe f) 1 (((n+1:ℕ):ℝ) * ∫ t in (0:ℝ)..1, f t) := by
  apply of_score
  · intro π
    refine sum_nonneg fun i _ => hf.nonnegative (by positivity) ((div_le_one (by positivity)).mpr ?_)
    exact Nat.cast_le.mpr (by simpa using card_le_univ (orbit π i))
  · exact mul_nonneg (by positivity) hf.integral_nonneg
  intro V _ _ v
  refine ⟨splitTest f v,fun π i j => split_unit v π i j hf,fun π => ?_⟩
  have h := local_jensen v π hc
  rw [Fintype.card_fin] at h
  have hs := sum_le_sum (s:=univ) fun i _ => one_probe v π i hf
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hs
  exact (add_le_add h le_rfl).trans (hs.trans
    (add_le_add (add_le_add le_rfl (diag v)) le_rfl))

end Bulk.Half
