module

public import Bulk.LittoralReverse

/-! # Sorting the cycle of a marked label across a particle interval -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
open Littoral
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
variable {G : Model S}  {w f : S → ℝ}
variable {δ ε H B : ℝ} {p : ℕ}


abbrev Root (S : Type) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Perm ι → ι → (ι → S) → ℝ≥0∞

structure Lawful (F : Root S) : Prop where
  meas : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (π : Perm ι) (i : ι), Measurable (F ι π i)
  symm : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (π : Perm ι) (i : ι) (Y : κ → S),
    F κ (e.permCongr π) (e i) Y = F ι π i (Y ∘ e)

variable {F U : Root S} {A : ℕ}

def charge (F : Root S) : Obs S := fun ι _ _ π X => ∑ i, F ι π i X

def book (G : Model S) (A N : ℕ) (F : Root S) :=
  ∑ n ∈ Icc A N, part G n (charge F _)

def line (G : Model S) (F : Root S) (i : ι) (π : Perm ι) :=
  ∫⁻ X, dens G.M G.E π X * F _ π i X ∂Measure.pi fun _ => G.μ

def page (G : Model S) (F : Root S) (n i : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n),
    line G F (Sum.inl 0) (sumCongr (finRotate (i+1)) π)

lemma line_map (hF : Lawful F) (e : ι ≃ κ) (π : Perm ι) (i : ι) :
    line G F (e i) (e.permCongr π) = line G F i π := by
  rw [line,line,← lintegral_comp_relabel e]
  refine lintegral_congr fun Y => ?_
  rw [hF.symm,Shore.dens,Shore.dens,links_permCongr,pairSum_comp]

lemma sort (G : Model S) (hF : Lawful F) (n : ℕ) :
    part G (n+1) (charge F _) = ∑ i ∈ range (n+1), page G F (n-i) i := by
  let W := fun (ι : Type) [Fintype ι] [DecidableEq ι] => line G F (ι:=ι)
  have hu (x : Fin (n+1)) : ∑ π, W _ x π = ∑ π, W (Fin (n+1)) 0 π := by
    rw [← Equiv.sum_comp (Equiv.swap 0 x).permCongr]
    exact sum_congr rfl fun π _ => by simpa [W] using (line_map (G:=G) hF (Equiv.swap 0 x) π 0)
  have he (π : Perm (Fin (n+1))) :
      (∫⁻ X, dens G.M G.E π X * charge F _ π X ∂Measure.pi fun _ => G.μ) = ∑ x, W _ x π := by
    erw [← lintegral_finsetSum _ (fun x _ => (dens_meas G.links G.pair π).mul (hF.meas π x))]
    exact lintegral_congr fun _ => mul_sum ..
  rw [part]
  simp_rw [he]
  rw [sum_comm];simp_rw [hu]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  exact BoseGas2D.Gas.Tag.sort W (fun _ _ _ _ _ _ e x π => line_map hF e π x) n

lemma pages (G : Model S) (hF : Lawful F) (A N : ℕ) :
    book G A N F = ∑ i ∈ range N, ∑ n ∈ range (N-(i+1)+1),
      if A ≤ i+1+n then page G F n i else 0 := by
  have hs : Icc A N = (range (N+1)).filter (A ≤ ·) := by ext; simp; omega
  have hz : part G 0 (charge F _) = 0 := by simp [part,charge]
  rw [book,hs,sum_filter,sum_range_succ',hz,ite_self,add_zero]
  have ha (n : ℕ) (hn : n ∈ range N) :
      (if A ≤ n+1 then part G (n+1) (charge F _) else 0) =
      ∑ i ∈ range N, if i ≤ n then (if A ≤ i+1+(n-i) then page G F (n-i) i else 0) else 0 := by
    rw [← sum_filter,show (range N).filter (· ≤ n) = range (n+1) by
      ext;simp;have := mem_range.mp hn;omega,sort G hF]
    refine Eq.trans (b:=∑ i ∈ range (n+1), if A ≤ n+1 then page G F (n-i) i else 0)
      (by rw [sum_ite_irrel, sum_const_zero]) ?_
    exact sum_congr rfl fun i hi => by rw [show i+1+(n-i) = n+1 by have := mem_range.mp hi;omega]
  rw [sum_congr rfl ha,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  refine sum_bij' (fun n _ => n-i) (fun n _ => n+i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn;simp only [mem_filter,mem_range] at *;omega
  · intro n hn;simp only [mem_filter,mem_range] at *;omega
  · intro n hn;exact Nat.sub_add_cancel (mem_filter.mp hn).2
  · intro n _;omega

end Bulk.Strait
