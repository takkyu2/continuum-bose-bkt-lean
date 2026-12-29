module

public import Bulk.BayPut
public import Bulk.FieldBoundPotential

/-! # Moving the distinguished label to an arbitrary position -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open Cut
variable {J : ℕ}

def rest {D : Type} (i : Fin (n+1)) (P : Vec D (n+1)) := drop (P ∘ swap 0 i)

lemma expose {D : Type} (i : Fin (n+1)) (P : Vec D (n+1)) :
    put (P i) (rest i P) = P ∘ swap 0 i := by
  funext l; cases l using Fin.cases <;> simp [put,rest,drop]

lemma tagged_rel (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (c : ℝ≥0∞) (i : Fin n) (W : Paths n j)
    (σ : Perm (Fin n)) : tagged L k I c i (W ∘ σ) = tagged L k I c (σ i) W := by
  have he (r) : atTime (W ∘ σ) r = atTime W r ∘ σ := rfl
  simp only [tagged,load,he,flag_perm]

lemma path_rel (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (W : Paths n j) (Q : Vec Space n)
    (σ : Perm (Fin n)) :
    pathWeight (energy v L m) h (W ∘ σ) (Q ∘ σ) = pathWeight (energy v L m) h W Q := by
  have he (r) :
      energy v L m (fun i => (W ∘ σ) i r) = energy v L m (fun i => W i r) :=
    FieldBound.energy_comp_equiv _ _ _ σ (atTime W r)
  unfold pathWeight
  simp_rw [he]
  congr 1
  exact Equiv.prod_comp σ (fun i => legKernel (Bulk.heat h) (W i) (fun _ => Q i))

lemma pathInt_rel (v : Space → ℝ≥0∞) (L h : ℝ) (m k : ℕ) (I : Finset (Fin j)) (c : ℝ≥0∞)
    (P Q : Vec Space n) (σ : Perm (Fin n)) (i : Fin n) :
    pathInt (energy v L m) h j (P ∘ σ) (Q ∘ σ) (tagged L k I c i) =
      pathInt (energy v L m) h j P Q (tagged L k I c (σ i)) := by
  unfold pathInt
  rw [volume_pi,← BoseGas2D.Gas.lintegral_comp_relabel σ]
  refine lintegral_congr fun W => ?_
  change pathWeight (energy v L m) h (consPath P W ∘ σ) (Q ∘ σ) *
    tagged L k I c i (consPath P W ∘ σ) = _
  rw [tagged_rel,path_rel]

theorem each_row (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hk : 0 < k) (hs : L / k ≤ √(duration h j)) (P Q : Vec Space (n+1)) (i : Fin (n+1)) :
    pathInt (energy v L (cutoff hv hL)) h j P Q (tagged L k I (credit v A R (duration h j) h) i) ≤
    risk v A R (duration h j) h I.card * (walk (duration h j) (P i) (Q i) *
      steps v L h (cutoff hv hL) j (rest i P) (rest i Q)) := by
  have he := zero_row hv hc hr hL hh hh' ht hi hk hs (P i) (Q i) (rest i P) (rest i Q)
  rwa [expose,expose,pathInt_rel,swap_apply_left] at he

end Bulk.Bay
