module

public import Bulk.BeaconSetup

/-! # Controlling the relative mass of the row after accounting for all other points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}
variable {R : Setting}

lemma Fits.total_fee (hc : Fits X R H j)
    (he : OutsideOK X σ G A B y ω) (i : Fin n) :
    ∑ k, fee X H (G \ T) A i k ≤ R.η*(32*(fraction X / 8)) := by
  let S := Finset.univ.filter fun k =>
    i ∈ G \ T ∧ k ∈ G \ T ∧ torusNorm X.L (A i - A k) ≤ 50*X.s
  have hS : S.card ≤ X.K := by
    by_cases hi : i ∈ G \ T
    · have hb := ((he.2.1 i (Finset.mem_sdiff.mp hi).1).1).1
      refine le_trans (Finset.card_le_card ?_) hb
      intro k hk
      obtain ⟨_,_,ha,hb⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨he.1 (Finset.mem_sdiff.mp ha).1,hb⟩
    · simp [S,hi]
  unfold fee
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (hc.room.loss_nn hc.good)).trans hc.budget


lemma Fits.fine (h : Fits X R H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) :
    Table.Fine (gas h.good hU σ S₁ S₂ A B y ω) (fraction X/8) R.η := by
  refine ⟨gas_small _ _ h.room,h.nn,h.le,?_⟩
  intro π hπ i
  have ht := outside h.good hU hπ
  refine ⟨fee X H (G \ (S₁ ∪ S₂)) A i,fun t => ?_,h.total_fee ht i,?_⟩
  · unfold fee;split; exact h.room.loss_nn h.good;exact le_rfl
  intro k x hx
  rw [fee_symm]
  exact h.room.row_cost (B := B ∘ π) (G:=G) (T:=S₁ ∪ S₂) (y:=y) (ω:=ω)
    (A:=A) h.good _ _ hx _

def admitted (X : Par) (G T : Finset (Fin n)) (A B y : Fin n → Space) (ω : Inner (Fin n) j) :=
  (G \ T).filter (Supplied X G T A B y ω)

lemma adm_meas {Ω : Type*} [MeasurableSpace Ω] {a e v : Ω → Fin n → Space}
    {f : Ω → Inner (Fin n) j} (hv : Measurable X.v) (ha : Measurable a)
    (he : Measurable e) (hm : Measurable v) (hf : Measurable f) (G T : Finset (Fin n)) :
    Measurable (fun x => (admitted X G T (a x) (e x) (v x) (f x)).card) :=
  measurable_card_filter _ (p:=fun i x => Supplied X G T (a x) (e x) (v x) (f x) i)
    (fun i => measurableSet_supplied hv ha he hm hf G T i)

lemma adm_congr {y' : Fin n → Space} (hy : ∀ i ∉ G \ T, y i = y' i) :
    admitted X G T A B y ω = admitted X G T A B y' ω := by
  unfold admitted Supplied
  rw [law_congr (fun i hi => hy i fun he => hi (Finset.mem_sdiff.mp he).1)
    (fun i hi => hy i fun he => (Finset.mem_sdiff.mp he).2 hi)]

lemma adm_eligible (h : Good X H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (ha : ∀ i, A i ∈ cell X.L) (π : Perm (Fin n)) {i : Fin n}
    (hi : i ∈ admitted X G (S₁ ∪ S₂) A (B ∘ π) y ω) (d : Way) :
    (matrix h hU σ S₁ S₂ A B y ω).Eligible i (π i) d := by
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
  have h1 := h.cover_four hv (ha i) hs
  exact ⟨⟨hi,fun u => (h1 u).1⟩,(h1 d).2⟩

end Bulk.Turn.Beacon
