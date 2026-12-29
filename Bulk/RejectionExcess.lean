module

public import Bulk.RejectionMoment

/-! # A shortage after screening despite a sufficient supply of strong rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rejection
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}


open Walk
variable {S S₀ : Finset Point}

def absent (L h B r s u H b D ε : ℝ) (c k : ℕ) (O : Point → Space) : Risk n j :=
  fun W π P z => lack L h B r s u H b D ε (O z) (2*c) k W π P

def excess (L h B r s u H b D ε : ℝ) (c k : ℕ) (O : Point → Space) : Risk n j :=
  fun W π P z => absent L h B r s u H b D ε c k O W π P z ∧
    ¬risk L h B r u H b D (4*c) k O W π P z

lemma absent_meas (L h B r s u H b D ε : ℝ) (c k : ℕ) (O : Point → Space) :
    Event (absent (n:=n) (j:=j) L h B r s u H b D ε c k O) :=
  fun _ _ _ => lack_meas ..

lemma excess_meas (L h B r s u H b D ε : ℝ) (c k : ℕ) (O : Point → Space) :
    Event (excess (n:=n) (j:=j) L h B r s u H b D ε c k O) :=
  fun W π z => (absent_meas L h B r s u H b D ε c k O W π z).inter
    ((Walk.event L h B r u H b D (4*c) k O W π z).compl)

lemma many (hp : Peak L h r s H b D k W π P I) {z : Point}
    (he : excess L h B r s u H b D ε c k O W π P z) :
    c ≤ (lost L h B r u H b D ε O k W I π P z).card := by
  obtain ⟨⟨J,hJ,hq⟩,hb⟩ := he
  have heq := Subset.antisymm (hp.2 _ hJ.1) (hJ.2 _ hp.1)
  subst J
  unfold Walk.risk Yard.poor at hb
  have hh := split L h B r u H b D ε (O z) k W I π P
  unfold lost
  omega

lemma debit_le (v : Space → ℝ≥0∞) (L h B r s u H b D ε : ℝ) (c l k : ℕ)
    (O : Point → Space) (W I : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j)
    (S : Finset Point) :
    let Z₀ := Side.parcel v L h r s H b D l k W I π P
    (c:ℝ≥0∞)^S.card * (Loss (excess L h B r s u H b D ε c k O) S W π P * Z₀) ≤
      mult S (lost L h B r u H b D ε O k W I π P) * Z₀ := by
  intro Z₀
  by_cases hp : Peak L h r s H b D k W π P I
  · unfold Loss Walk.miss
    split
    · rename_i he
      rw [one_mul,← prod_const]
      exact mul_le_mul_left (Finset.prod_le_prod fun i hi => Nat.cast_le.mpr (many hp (he i hi))) _
    simp only [zero_mul,mul_zero,zero_le]
  simp only [Z₀,Side.parcel,ite_eq_right hp,mul_zero,le_refl]

lemma supply_le (F : Fit ha v C R L h r s A H) (hd : 0 ≤ D) (hb : 45*B ≤ r)
    (l : ℕ) (O : Point → Space) (W I : Finset (Fin n)) (π : Perm (Fin n)) (P : Paths n j)
    (S : Finset Point) :
    let Z₀ := Side.parcel v L h r s H b D l k W I π P
    mult S (allRows L B O I P) * Z₀ ≤ (ENNReal.ofReal D)^S.card * Z₀ := by
  intro Z₀
  by_cases hp : Peak L h r s H b D k W π P I
  · rw [← prod_const]
    refine mul_le_mul_left (Finset.prod_le_prod fun z _ => ?_) _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (cap F hd hb hp (O z))
  simp only [Z₀,Side.parcel,ite_eq_right hp,mul_zero,le_refl]

end Bulk.Rejection
