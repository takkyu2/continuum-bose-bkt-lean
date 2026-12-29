module

public import Bulk.LittoralLayer

/-! # Sorting an observable with one marked short cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory Finset
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)

structure Model (S : Type) [MeasurableSpace S] where
  μ : Measure S
  sigma : SigmaFinite μ
  M : S → S → ℝ≥0∞
  E : S → S → ℝ
  links : Measurable (Function.uncurry M)
  pair : Measurable (Function.uncurry E)
  pos : ∀ x y, 0 ≤ E x y
  symm : ∀ x y, E x y = E y x

attribute [instance] Model.sigma

abbrev Obs (S : Type) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Perm ι → (ι → S) → ℝ≥0∞

structure Legal (F : Obs S) : Prop where
  meas : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι), Measurable (F ι π)
  symm : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (π : Perm ι) (Y : κ → S), F κ (e.permCongr π) Y = F ι π (Y ∘ e)

variable {G : Model S} {F U : Obs S}

def part (G : Model S) (n : ℕ) (F : Perm (Fin n) → (Fin n → S) → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π, ∫⁻ X, dens G.M G.E π X * F π X ∂Measure.pi fun _ => G.μ

def total (G : Model S) (N : ℕ) (F : Obs S) :=
  ∑ n ∈ range (N+1), part G n (F _)

def tier (q : ℕ) (g : S → ℝ) (r : ℕ) (F : Obs S) : Obs S :=
  fun ι _ _ π X => F ι π X * layer q g r π X

def entry (G : Model S) (q : ℕ) (g : S → ℝ) (r : ℕ) (F : Obs S)
    (i : ι) (π : Perm ι) :=
  ∫⁻ X, dens G.M G.E π X * F _ π X * mark q g r π i X ∂Measure.pi fun _ => G.μ

lemma entry_map (hF : Legal F) (e : ι ≃ κ) (π : Perm ι) (i : ι) :
    entry G q g r F (e i) (e.permCongr π) = entry G q g r F i π := by
  rw [entry,entry,← lintegral_comp_relabel e]
  refine lintegral_congr fun Y => ?_
  rw [hF.symm,mark_map,Shore.dens,Shore.dens,links_permCongr,pairSum_comp]

def cellMass (G : Model S) (q : ℕ) (g : S → ℝ) (r : ℕ) (F : Obs S) (n i : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n),
    entry G q g r F (Sum.inl 0) (sumCongr (finRotate (i+1)) π)

lemma sort_entry (hg : Measurable g) (hF : Legal F) (G : Model S) (q r n : ℕ) :
    ((r+1:ℕ):ℝ≥0∞) * part G (n+1) (tier q g (r+1) F _) =
      ∑ i ∈ range (n+1), cellMass G q g r F (n-i) i := by
  let W := fun (ι : Type) [Fintype ι] [DecidableEq ι] => entry G q g r F (ι:=ι)
  have hu (x : Fin (n+1)) : ∑ π, W _ x π = ∑ π, W (Fin (n+1)) 0 π := by
    rw [← Equiv.sum_comp (Equiv.swap 0 x).permCongr]
    exact sum_congr rfl fun π _ => by simpa [W] using
      (entry_map (G:=G) (q:=q) (g:=g) (r:=r) hF (Equiv.swap 0 x) π 0)
  have he (π : Perm (Fin (n+1))) :
      ((r+1:ℕ):ℝ≥0∞) * (∫⁻ X, dens G.M G.E π X * tier q g (r+1) F _ π X
        ∂Measure.pi fun _ => G.μ) = ∑ x, W _ x π := by
    have hm := dens_meas G.links G.pair π
    erw [← lintegral_const_mul _ (hm.mul ((hF.meas π).mul (layer_meas hg q (r+1) π))),
      ← lintegral_finsetSum _ (fun x _ => (hm.mul (hF.meas π)).mul (mark_meas hg q r π x))]
    refine lintegral_congr fun X => ?_
    simp only [Pi.mul_apply,← mul_sum,← layer_step]
    ring
  rw [part,mul_left_comm,mul_sum]
  simp_rw [he]
  rw [sum_comm];simp_rw [hu]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  exact BoseGas2D.Gas.Tag.sort W (fun _ _ _ _ _ _ e x π => entry_map hF e π x) n

lemma zero_entry (G : Model S) (q r : ℕ) (g : S → ℝ) (F : Obs S) :
    part G 0 (tier q g (r+1) F _) = 0 := by
  have h (π : Perm (Fin 0)) : (cycles π).powersetCard (r+1) = ∅ :=
    powersetCard_eq_empty.mpr (lt_of_le_of_lt (cycles_card π) (by simp))
  simp [part,tier,layer,coeff,h]

lemma past (G : Model S) (g : S → ℝ) (F : Obs S) (r n : ℕ) (hi : q ≤ i) :
    cellMass G q g r F n i = 0 := by
  simp [cellMass,entry,mark,bonus,BoseGas2D.Gas.Tag.card_block,show ¬i+1 ≤ q by omega]

end Bulk.Littoral
