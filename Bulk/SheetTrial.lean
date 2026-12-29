module

public import Bulk.SheetHits
public import Bulk.SheetFlip

/-! # Extract equally many independent horizontal and vertical flips -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Finset Classical
open scoped ENNReal
open Planar Phase
open Bulk.RelayShift (Pairs Hits factor flipAvg pool avg)
variable {n b M u : ℕ} [NeZero n] {m : Mask n} {z : Plane}
open Bulk.Roll (Short extract_one)
open Bulk.RelayShift (many_nn pool_ge)

lemma extract_plane {c : ℝ} (hc : 0 ≤ c) (h : good M z m)
    (hu : c ≤ factor b u)
    {f : Data n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, 1 ≤ (flipAvg (stepAt n z 1))^[u] ((flipAvg (stepAt n z 0))^[u] f) x) :
    (Fintype.card (Coins n (M*(2*b))):ℝ)*(c^2) ≤
      ∑ x : Coins n (M*(2*b)), f (entry z m x) := by
  let G := fun (_ : Row b) => entry (M:=M) z m
  let S : Finset (Row b) := univ.map Function.Embedding.inl
  let T : Finset (Row b) := univ.map Function.Embedding.inr
  have ht : T ⊆ univ \ S := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun hs => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hi
    obtain ⟨j,hj,he⟩ := mem_map.mp hs
    cases he
  have hs : S.card = b := by simp only [S,card_map,card_univ,Fintype.card_fin]
  have ht' : T.card = b := by simp only [T,card_map,card_univ,Fintype.card_fin]
  have hh : c*(c*1) ≤ pool G univ f 0 := by
    refine extract_one hf (by positivity) (subset_univ S) (fun _ _ => pairs h 0)
      (u:=u) (by rw [hs];exact hu) ?_ 0
    exact extract_one (many_nn hf _ _) zero_le_one ht (fun _ _ => pairs h 1)
      (u:=u) (by rw [ht'];exact hu) (pool_ge _ _ hb)
  unfold pool avg G at hh
  simp_rw [zero_add,entry_pack] at hh
  rw [← Equiv.sum_comp (pack n M b),← Fintype.card_congr (pack n M b),mul_comm]
  have hp : 0 < (Fintype.card (Row b → Coins n M):ℝ) := by exact_mod_cast Fintype.card_pos
  rwa [← le_div_iff₀ hp,show c^2=c*(c*1) by ring]

end BoseGas2D.Gas.Sheet
