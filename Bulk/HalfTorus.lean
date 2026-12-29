module

public import Bulk.HalfTrace
public import Bulk.Reduced
public import Bulk.RareArmsMix
public import Bulk.SlabTrace

/-! # Periodization before projecting the particle labels -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard Kernel Block

abbrev box (L : ℝ) : Measure Space := volume.restrict (cell L)
abbrev Winding (n : ℕ) := Multiplicative (Fin n → Fin 3 → ℤ)

local instance (n : ℕ) : Countable (Winding n) := inferInstanceAs (Countable (Fin n → Fin 3 → ℤ))

variable {v : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

def shift (L : ℝ) (g : Winding n) := Cut.move L ⟨1,g.toAdd⟩

lemma shift_fold (hL : 0 < L) (n : ℕ) :
    Cut.IsFold (shift (n:=n) L) volume (confM (box L) n) 1 where
  mul g k X := by
    funext i
    change X i + period L (g.toAdd i + k.toAdd i) = X i + period L (k.toAdd i) + period L (g.toAdd i)
    rw [Unfold.period_add]
    abel
  measurable g := Cut.measurable_move L _
  ne_zero := one_ne_zero
  ne_top := ENNReal.one_ne_top
  fold f hf := by
    have hm (g : Winding n) : Measurable fun X => f (shift L g X) :=
      hf.comp (Cut.measurable_move _ _)
    rw [one_mul,lintegral_tsum fun g => (hm g).aemeasurable,Cut.lintegral_space_eq hL]
    change _ = ∑' g : Winding n, ∫⁻ X, f (shift L g X) ∂Slab.cellConf L n
    rw [← Slab.cellVol_eq]
    rfl

lemma shift_inv (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) :
    Cut.IsInvariantKernel (shift (n:=n) L) (lifted v L t) where
  measurable := (lifted_invariant hv hL ht).measurable
  inv g := (lifted_invariant hv hL ht).inv ⟨1,g.toAdd⟩

def heat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) : Matrix (box L) n :=
  ⟨mass (shift L) (lifted v L t),measurable_mass (shift_fold hL n) (shift_inv hv hL ht)⟩

lemma heat_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    (heat hv hL ht n).1 X Y = ∑' u : Fin n → Fin 3 → ℤ,
      lifted v L t X (fun i => Y i + period L (u i)) := rfl

lemma heat_bose (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) :
    ∑ π : Perm (Fin n), (heat hv hL ht n).1 X (Y ∘ π) = symHeat v L t X Y := by
  simp only [heat_sum,symHeat,mass,Cut.tsum_move]
  rfl

lemma heat_perm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Invariant (heat hv hL ht n) := by
  intro π X Y
  rw [heat_sum,heat_sum,← (Equiv.arrowCongr π.symm (Equiv.refl (Fin 3 → ℤ))).tsum_eq]
  refine tsum_congr fun u => ?_
  have he (Q : Fin n → Space) : Cut.move L ⟨π,0⟩ Q = Q ∘ π := by
    funext i
    simp [Cut.move,Unfold.period_zero]
  have h := (lifted_invariant hv hL ht).inv ⟨π,0⟩ X (fun i => Y i + period L (u i))
  rw [he,he] at h
  exact h

lemma heat_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    star (heat hv hL ht n) = heat hv hL ht n := by
  refine Ker.ext fun X Y => ?_
  rw [star_apply]
  change mass (shift L) (lifted v L t) Y X = mass (shift L) (lifted v L t) X Y
  unfold mass
  rw [← (Equiv.inv (Winding n)).tsum_eq fun g => lifted v L t X (shift L g Y)]
  refine tsum_congr fun g => ?_
  have h := (shift_inv hv hL ht).inv g⁻¹ Y (shift L g X)
  rw [← (shift_fold hL n).mul, inv_mul_cancel,
    show shift L (1 : Winding n) X = X from Cut.move_one L X] at h
  rw [← h,lifted,plane_symm hv hL ht]
  rfl

lemma heat_join (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    heat hv hL ht n * heat hv hL ht n = heat hv hL (show 0 < 2*t by positivity) n := by
  refine Ker.ext fun X Y => ?_
  have h := mass_chain (shift_fold hL n) (shift_inv hv hL ht) (shift_inv hv hL ht)
    (lifted_join hv hL ht) X Y
  rw [one_mul] at h
  exact h.symm

lemma heat_pow (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n q : ℕ) :
    dyadicPow q (heat hv hL ht n) = heat hv hL (show 0 < 2^q*t by positivity) n := by
  induction q generalizing t with
  | zero => simp [dyadicPow]
  | succ q ih =>
    rw [dyadicPow,heat_join,ih]
    congr 1
    ring

end Bulk.Half
