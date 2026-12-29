module

public import Bulk.BeaconFine
public import Bulk.BeaconEstimate

/-! # Observables before and after integrating the mobile midpoints -/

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

def pairRate (X : Par) (σ : Finset (Fin n)) (π : Perm (Fin n)) :=
  ENNReal.ofReal (σ.card + (fraction X/8)^2 * Table.collisions π σ)

def reading (X : Par) [NeZero X.N] (σ E : Finset (Fin n)) (L : Finset (Vertex X.N))
    (π : Perm (Fin n)) (w : ℝ≥0∞) : Reading X.N → ℝ≥0∞
  | .count => w * E.card
  | .pairs => w * pairRate X σ π
  | .flags V => if V ⊆ L then w else 0

def measureAt (X : Par) [NeZero X.N] (σ G T : Finset (Fin n)) (A B y : Fin n → Space)
    (ω : Inner (Fin n) j) (π : Perm (Fin n)) (w : ℝ≥0∞) : Reading X.N → ℝ≥0∞
  | l => reading X σ (admitted X G T A B y ω) (flag X G T A B y ω) π w l

variable [NeZero X.N]

lemma abstract_table [NeZero n] {T : Table (Fin n)} {g : T.Gas} {σ : Finset (Fin n)}
    (he : Net.Refined R.b R.m R.ε) (hp : 0 < R.p) (hb : 0 ≤ R.B)
    (ht : Tail R.m (4*X.M₁) (fraction X/8) R.p)
    (h : Table.Fine g (fraction X/8) R.η) (hc : Table.Covered T σ R.b R.k X.K)
    (L : Perm (Fin n) → Finset (Vertex X.N)) (E : Perm (Fin n) → Finset (Fin n))
    (hs : ∀ π, ∀ z ∈ region R.b R.k, embed X.N z ∉ L π → T.Supply (4*X.M₁) π z)
    (hd : ∀ π, ∀ i ∈ E π, T.Eligible i (π i) none) :
    Estimate X R (fun π => reading X σ (E π) (L π) π (g.total π)) := by
  let F := fun π z => embed X.N z ∈ L π
  have h' := h.compare he (Nat.cast_nonneg X.K) hb hc F hp.le ht hs E hd
  simp only [Estimate,lossSum,reading,Finset.empty_subset,ite_true]
  refine h'.trans (add_le_add le_rfl (mul_le_mul_right
    (Finset.sum_le_sum fun V _ => mul_le_mul_right (Finset.sum_le_sum fun π _ => ?_) _) _))
  have hi : V.image (embed X.N) ⊆ L π ↔ ∀ z ∈ V, F π z := Finset.image_subset_iff
  by_cases ht : ∀ z ∈ V, F π z
  · rw [ite_eq_left ht,ite_eq_left (hi.mpr ht)]
  · rw [ite_eq_right ht];exact zero_le

lemma Fits.table [NeZero n] (h : Fits X R H j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (ha : ∀ i, A i ∈ cell X.L) (B y : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (ω : Inner (Fin n) j) :
    Estimate X R (fun π => measureAt X σ G (S₁ ∪ S₂) A (B ∘ π) y ω π
      ((gas h.good hU σ S₁ S₂ A B y ω).total π)) := by
  exact abstract_table h.refined h.price h.mass h.trials
    (h.fine (σ:=σ) (A:=A) (B:=B) (S₁:=S₁) (S₂:=S₂) (ω:=ω) (y:=y) hU)
    (h.covered hU ha)
    (fun π => flag X G (S₁ ∪ S₂) A (B ∘ π) y ω)
    (fun π => admitted X G (S₁ ∪ S₂) A (B ∘ π) y ω)
    (fun π z hz hn => matrix_supply h.good hU hv ha h.complete.le π z hz hn)
    (fun π _ hi => adm_eligible h.good hv hU ha π hi none)

def observe (X : Par) [NeZero X.N] (U : Weights n j) (A B : Fin n → Space)
    (σ G S₁ S₂ : Finset (Fin n)) (π : Perm (Fin n)) (l : Reading X.N)
    (θ : Frozen n j G) (y : Fin n → Space) :=
  measureAt X σ G (S₁ ∪ S₂) A B y (outer G θ) π
    ((piece X U σ G S₁ S₂ A B (outer G θ)).density X.L X.r₀ y) l

lemma obs_meas {Ω : Type*} [MeasurableSpace Ω] {a e v : Ω → Fin n → Space}
    {θ : Ω → Frozen n j G} (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (ha : Measurable a) (he : Measurable e) (ht : Measurable θ) (hy : Measurable v)
    (σ S₁ S₂ : Finset (Fin n)) (π : Perm (Fin n)) (l : Reading X.N) :
    Measurable fun x => observe X U (a x) (e x) σ G S₁ S₂ π l (θ x) (v x) := by
  have ho := (measurable_outer G).comp ht
  have hm := measurable_density hv hU σ S₁ S₂ ha he hy ho
  cases l with
  | count =>
    exact hm.mul ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      (adm_meas hv ha he hy ho G (S₁ ∪ S₂)))
  | pairs => exact hm.mul_const _
  | flags V =>
    exact Measurable.ite (measurableSet_subset_flag hv ha he hy ho G (S₁ ∪ S₂) V)
      hm measurable_const

end Bulk.Turn.Beacon
