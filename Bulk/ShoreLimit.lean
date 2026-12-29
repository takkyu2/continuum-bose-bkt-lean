module

public import Bulk.ShoreGrid

/-! # The spatial cycle recursion for the continuum Gibbs state -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

lemma good_lim (hf : Measurable f) (hL : 0 < L) (ht : 0 < t)
    {Ks : ℕ → ∀ k, Tag.Kernel k} {K : ∀ k, Tag.Kernel k}
    (hK : ∀ j k, IsDominated t (Ks j k))
    (hlim : ∀ k X Y, Tendsto (fun j => Ks j k X Y) atTop (𝓝 (K k X Y)))
    (h : ∀ j, good B n P a (fun k y => event L B f y (Ks j k))
        (Tag.mass L (Ks j n) (fun _ => 1))) :
    good B n P a (fun k y => event L B f y (K k)) (Tag.mass L (K n) (fun _ => 1)) := by
  have hy (k : ℕ) (y : ℝ) := event_lim (B:=B) (a:=y) hL ht hf (fun j => hK j k) (hlim k)
  have hz := Tag.tendsto_mass hL ht (fun _ => 1) (fun j => hK j n) (hlim n)
  exact ⟨le_of_tendsto_of_tendsto' (hy n a) hz (fun j => (h j).1),
    le_of_tendsto_of_tendsto' ((hy n a).const_mul (max a 0))
      (tendsto_finsetSum _ (fun i _ => (hy (n-(i+1)) (a-((i+1:ℕ):ℝ))).const_mul (P i)))
        (fun j => (h j).2)⟩

def num (v : Space → ℝ≥0∞) (L T : ℝ) (B : ℕ) (f : Space → ℝ) (n : ℕ) (a : ℝ) :=
  event (n:=n) L B f a (planeKernel v L (1/T))

def den (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) := (partitionFunction v L T n 0).re

theorem continuum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (B n : ℕ) (a : ℝ) :
    good B n (price L T f) a (num v L T B f) (den v L T n) := by
  have ht := one_div_pos.mpr hT
  rw [den,partitionFunction_zero hv.measurable hL hT,Complex.ofReal_re,← Tag.mass_one]
  refine good_lim (Ks:=fun m k => boundedKernel (energy v L m) (1/T) (ι:=Fin k))
    (K:=fun k => planeKernel v L (1/T) (ι:=Fin k))
    hf hL ht (fun m _ => isDominated_boundedKernel hv.measurable L ht m)
    (fun _ => tendsto_boundedKernel hv.measurable L ht) ?_
  intro m
  exact good_lim (Ks:=times v L T m) hf hL ht
    (fun j _ => isDominated_gridKernel hv.measurable L ht m j)
    (fun _ => tendsto_gridKernel_energy hv.measurable L ht m)
    (fun j => grid hv hL hT hf hp hf₀ hf₁ m j B n a)

end Bulk.Shore
