module

public import Bulk.RoutePrice

/-! # Reducing the average lost volume to probabilities of simultaneous flags -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {X : ι → Point} {w : (ι → Paint) → ℝ} {p : ℝ}

omit [DecidableEq ι] in
lemma deficit_le (b m j : ℕ) (X : ι → Point) (c : ι → Paint) :
    deficit b m j X c ≤ tabulate b j (fun T => mark (∀ z ∈ T, short m X c z)) := by
  refine Finset.sum_le_sum fun z hz => ?_
  have ht : z ∈ leaves b allSites j 0 := by rwa [whole]
  let f := fun k => ∑ T ∈ records b j k z, mark (∀ t ∈ T, short m X c t)
  have hn (k) (_ : k ∈ Finset.Icc 0 j) : 0 ≤ f k := Finset.sum_nonneg fun _ _ => mark_nn _
  by_cases he : z ∈ leaves b (adopted b m X c) j 0
  · rw [mark_false (not_not.mpr he)]
    exact Finset.sum_nonneg hn
  obtain ⟨k,hk,y,hy,hsub,h1,h2⟩ := leaf_missing (F := short m X) c ht
    (show leaves b allSites j 0 ⊆ region b j by rw [whole]) he
  obtain ⟨T,ht',hs,hm⟩ := discarded h1 h2
  have hT : T ∈ records b j k z :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hs.trans hsub),y,hy,ht'⟩
  rw [mark_true he]
  refine le_trans ?_ (Finset.single_le_sum hn hk)
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => mark (∀ t ∈ T,short m X c t))
    (fun _ _ => mark_nn _) hT)
  exact (mark_true hm).ge

lemma avg_tabulate {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (b j : ℕ) (f : Ω → Finset Point → ℝ) :
    avg w (fun i => tabulate b j (f i)) = tabulate b j (fun T => avg w (fun i => f i T)) := by
  unfold avg
  rw [tabulate_sum b j _ (fun i T => w i * f i T)]
  simp only [tabulate,Finset.mul_sum]

lemma avg_deficit (hw : UnitLaw w) {F : Point → Prop}
    (h : ∀ T ⊆ region b j, chance w (fun c => ∀ z ∈ T, short m X c z) ≤
      addFlags (region b j) p (fun U => mark (∀ z ∈ U, F z)) T) :
    avg w (deficit b m j X) ≤
      ∑ U ∈ (region b j).powerset, price b j p U * mark (∀ z ∈ U, F z) := by
  refine (hw.mono (deficit_le b m j X)).trans ?_
  rw [avg_tabulate w b j (fun c T => mark (∀ z ∈ T,short m X c z)),
    ← addFlags_eq b j p (fun U => mark (∀ z ∈ U, F z))]
  exact tabulate_mono h

end Bulk.Route
