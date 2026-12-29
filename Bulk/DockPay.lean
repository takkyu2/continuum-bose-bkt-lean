module

public import Bulk.DockBoth

/-! # Union bound in the positive heat trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

lemma miss_meas (L R b x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) :
    Measurable (miss L R b x O k π) := by
  let D := univ.filter fun i => k < (orbit π i).card
  have he : {P | Plenty L R b x O k π P} = {P | Many L R b x O P D} := by
    ext P
    constructor
    · rintro ⟨S,hS,hp⟩
      exact ⟨S,fun i hi => mem_filter.mpr ⟨mem_univ _,(hp i hi).1⟩,hS,fun i hi => (hp i hi).2⟩
    rintro ⟨S,hD,hS,hp⟩
    exact ⟨S,hS,fun i hi => ⟨(mem_filter.mp (hD hi)).2,hp i hi⟩⟩
  exact Measurable.ite (he.symm ▸ many_meas L R b x O D : MeasurableSet {P | Plenty L R b x O k π P})
    measurable_const measurable_const

lemma plus {F G : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (hF : ∀ π, Measurable (F π)) :
    Tide.trace hv hL hT (fun π P => F π P + G π P) =
      Tide.trace hv hL hT F + Tide.trace hv hL hT G := by
  have hm : Measurable (fun P : Vec Space n => ∑ π, F π P *
      (Half.heat hv hL (one_div_pos.mpr hT) n).1 P (P ∘ π)) := by
    refine Finset.measurable_sum _ (fun π _ => ?_)
    exact (hF π).mul ((Half.heat hv hL (one_div_pos.mpr hT) n).measurable_comp
      measurable_id (by fun_prop))
  unfold Tide.trace
  rw [← mean_add L hm]
  simp only [add_mul,Finset.sum_add_distrib]

lemma prices (h : Separated L (2*R) O) (hR : 0 < R) (hr : R₀ ≤ R) (hs : s ≤ R)
    (hb : b ≤ 2*(2*R)) (hx : 3*x ≤ y) (ha : 0 ≤ α)
    (k : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :
    lost L R b s x O k π P ≤ fac (-(α*x))*fac (α*shortage L (2*R) b O n P) +
      (miss L R₀ b y O k π P + many k (Far L R s O) x π P) := by
  unfold lost miss many Deck.flag
  by_cases hh : Plenty L R₀ b y O k π P
  · rw [if_pos hh,zero_add]
    split
    · exact zero_le
    rename_i hl
    split
    · exact le_add_left le_rfl
    rename_i hf
    have hc := not_le.mp (fun hc => hl (paired h hR hr hs hb hx hh hc (not_le.mp hf).le))
    refine le_add_right ?_
    rw [fac_mul,← fac_zero,fac_le]
    linarith [mul_le_mul_of_nonneg_left hc.le ha]
  rw [if_neg hh]
  split
  · exact zero_le
  exact le_add_left (le_add_right le_rfl)

end Bulk.Dock
