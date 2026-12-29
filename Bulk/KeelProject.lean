module

public import Bulk.KeelFrame

/-! # Integrating the forced positions with one side of each interval fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}

def left (r m : ℕ) : Fin r ↪ Fin (r+m) :=
  Function.Embedding.inl.trans finSumFinEquiv.toEmbedding

def project (L : ℝ) (g : Space → ℝ≥0∞) (r m : ℕ) (J : Vec Space (r+m) → ℝ≥0∞) :=
  ∫⁻ Q, (∏ i, g (Q (left r m i))) * J Q ∂Measure.pi fun _ => box L

def pack (X : Front k r → Space) (Y : Back r m → Space) : Layout k r m :=
  Sum.elim X Y ∘ (fromZero k).symm

lemma pack_ends (X : Front k r → Space) (Y : Back r m → Space) :
    ends (fromZero k) (pack X Y) = Y ∘ finSumFinEquiv.symm := by
  funext u
  simp [ends,pack]

lemma pack_cost (L t : ℝ) (M : Space → Space → ℝ≥0∞)
    (X : Front (j+1) r → Space) (Y : Back r m → Space) :
    bundle L t M (pack X Y) =
      ∏ i, string L t M (Y (.inl i)) (fun u : Fin (j+1) => X (i,u)) := by
  refine prod_congr rfl fun i _ => ?_
  have he (u : Fin (j+1)) : pack X Y (.inl (i,u.castSucc)) = X (i,u) := by
    rw [← fromZero_left (m:=m)];simp only [pack,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  have hl : pack X Y (.inl (i,Fin.last (j+1))) = Y (.inl i) := by
    rw [← fromZero_head (m:=m)];simp only [pack,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  have hp := snoc_string L t M (fun u : Fin (j+2) => pack X Y (.inl (i,u)))
  simp only [he,hl] at hp
  simpa only [hl] using hp

lemma push (hL : 0 < L) (ht : 0 < t) (hM : Measurable (Function.uncurry M))
    (hJ : Measurable J) (j : ℕ) :
    (∫⁻ P : Layout (j+1) r m, bundle L t M P * J (ends (fromZero _) P)
      ∂Measure.pi fun _ => box L) =
    project L (marginal L ((j+1:ℕ)*t) M) r m J := by
  rw [decompose (f:=fun P => bundle L t M P * J (ends (fromZero (j+1)) P)) (fromZero (j+1)) ((bundle_meas hM L t).mul (hJ.comp (ends_meas (fromZero (j+1))))),project,
    ← lintegral_comp_relabel (finSumFinEquiv : Back r m ≃ Fin (r+m)).symm]
  refine lintegral_congr fun Y => ?_
  change (∫⁻ X, bundle L t M (pack X Y) * J (ends (fromZero _) (pack X Y))
    ∂Measure.pi fun _ => box L) = _
  let f (i : Fin r) := string (j:=j) L t M (Y (.inl i))
  have hm (i : Fin r) : Measurable (f i) := string_meas hM _ _ _ _
  have hh : Measurable fun X : Front (j+1) r → Space => ∏ i, f i (fun u => X (i,u)) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (f:=fun X : Front (j+1) r → Space => fun u => X (i,u)) (by fun_prop)
  simp_rw [pack_cost,pack_ends]
  rw [lintegral_mul_const _ hh,array _ hm]
  simp only [f,string_int hL ht hM,Function.comp_apply,left,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rfl

end Bulk.Keel
