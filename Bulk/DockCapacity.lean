module

public import Bulk.PierBound

/-! # Bounding the preimage of the labels excluded by a packing -/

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

def region (L R : ℝ) (O : Fin m → Space) (P : Vec Space n) :=
  univ.filter fun i => At L R O (P i)

lemma inside_count (h : Separated L R O) (hR : 0 < R) (P : Vec Space n) :
    ((region L R O P).card:ℝ) ≤ population L R O P := by
  rw [pop_sum]
  simp_rw [← zone_at]
  have he : ((region L R O P).card:ℝ) = ∑ _i ∈ region L R O P, (1:ℝ) := by simp
  rw [he]
  refine le_trans (sum_le_sum (g:=fun i => zone L R O (P i)) (fun i hi => ?_))
    (sum_le_univ_sum_of_nonneg (fun _ => Dune.wells_nn _ _ _ _))
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact (zone_one h hR hj).ge

lemma avoid (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (π : Perm (Fin n)) (P : Vec Space n) (k : ℕ) :
    ∃ V : Finset (Fin n), (V.card:ℝ) ≤ shortage L R b O n P ∧
      ∀ i ∉ V, At L R O (P (path π i k)) → ∀ l ∉ V, At L R O (P (path π l k)) →
        i ≠ l → b ≤ torusNorm L (P (path π l k)-P (path π i k)) := by
  obtain ⟨U,hu,hp⟩ := packed h hR hb P
  let D := region L R O P
  have hs : U ⊆ D := fun i hi => mem_filter.mpr ⟨mem_univ _,(hp _ hi).1⟩
  let V := (D \ U).image (π^k).symm
  have ht (i) (hi : i ∉ V) (he : At L R O (P (path π i k))) : path π i k ∈ U := by
    by_contra hf
    exact hi (mem_image.mpr ⟨path π i k,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hf⟩,(π^k).symm_apply_apply _⟩)
  refine ⟨V,?_,fun i hi he l hl hg hne => (hp _ (ht _ hi he)).2 _ (ht _ hl hg)
    (fun e => hne ((π^k).injective e))⟩
  unfold V shortage
  rw [card_image_of_injective _ (π^k).symm.injective,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),hu]
  exact sub_le_sub (inside_count h hR P) le_rfl

end Bulk.Dock
