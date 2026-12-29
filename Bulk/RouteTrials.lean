module

public import Bulk.RouteJoint
public import Bulk.RouteDeficit

/-! # Joint marking errors combined with possible failures of the supply -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


def Tail (m M : ℕ) (r p : ℝ) := 4 * ((2:ℝ)^(8*m) * (1-r/2)^M) ≤ p

lemma trials_exist (m : ℕ) {r p : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 < p) :
    ∃ M : ℕ, 1 ≤ M ∧ Tail m (4*M) r p := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < p/(4*2^(8*m:ℕ))) (show 1-r/2 < 1 by linarith)
  refine ⟨k+1,by omega,?_⟩
  have h1 := (pow_le_pow_of_le_one (show 0 ≤ 1-r/2 by linarith)
    (by linarith) (show k ≤ 4*(k+1) by omega)).trans hk.le
  rw [le_div_iff₀' (by positivity),mul_assoc] at h1
  exact h1

variable {X : ι → Point} {w : ι → Paint → ℝ} {T : Finset Point} {r p : ℝ} {M : ℕ}

variable {a : (ι → Paint) → ℝ}

lemma short_est (hw : RebateLaw w a) (hr : r ≤ 1) (ht : Tail m M r p)
    (h : ∀ z ∈ T, Ready X w r M z) :
    chance a (fun c => ∀ z ∈ T, short m X c z) ≤ p^T.card := by
  let d := fun (f : T → Way) (z : Point) => if hz : z ∈ T then f ⟨z,hz⟩ else none
  have hh (c : ι → Paint) (hc : ∀ z ∈ T, short m X c z) :
      ∃ f ∈ (Finset.univ : Finset (T → Way)), ∀ z ∈ T, (bunch X c z (d f z)).card < 8*m := by
    choose g hg using (fun z : T => hc z z.property)
    exact ⟨g,Finset.mem_univ _,fun z hz => by simpa [d,hz] using hg ⟨z,hz⟩⟩
  refine (hw.unit.union_est
    (fun f c => ∀ z ∈ T, (bunch X c z (d f z)).card < 8*m) hh).trans ?_
  refine (Finset.sum_le_sum fun f _ => joint X T m (d f) hw h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,ways,Fintype.card_coe]
  push_cast
  rw [← mul_pow]
  have : 0 ≤ 1-r/2 := by linarith
  exact pow_le_pow_left₀ (by positivity) ht _

lemma short_flags (hw : RebateLaw w a) (hr : r ≤ 1) (hp : 0 ≤ p) (ht : Tail m M r p)
    {F : Point → Prop} (h : ∀ z ∈ region b j, ¬F z → Ready X w r M z) (hT : T ⊆ region b j) :
    chance a (fun c => ∀ z ∈ T, short m X c z) ≤
      addFlags (region b j) p (fun U => mark (∀ z ∈ U, F z)) T := by
  let U := T.filter F
  have hu : U ⊆ T := Finset.filter_subset _ _
  have hu' : U ∈ (region b j).powerset := Finset.mem_powerset.mpr (hu.trans hT)
  have hg : ∀ z ∈ T \ U, Ready X w r M z := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hz
    exact h z (hT h1) (fun hf => h2 (Finset.mem_filter.mpr ⟨h1,hf⟩))
  refine le_trans (hw.unit.chance_mono
    (q := fun c => ∀ z ∈ T \ U, short m X c z)
    (fun c hc z hz => hc _ (Finset.mem_sdiff.mp hz).1)) ?_
  refine (short_est hw hr ht hg).trans ?_
  unfold addFlags
  refine le_trans ?_ (Finset.single_le_sum (fun u _ =>
    mul_nonneg (part_nn hp u T) (mark_nn (∀ z ∈ u, F z))) hu')
  rw [part,ite_eq_left hu,mark_true (show ∀ z ∈ U,F z from fun _ hz => (Finset.mem_filter.mp hz).2),
    mul_one,Finset.card_sdiff_of_subset hu]

end Bulk.Route
