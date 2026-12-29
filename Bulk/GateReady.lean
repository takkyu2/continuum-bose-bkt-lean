module

public import Bulk.PorchBound

/-! # A supply of confined real segments with controlled exposure at both ends -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}


def start (Y : Paths n j) (i : Fin n) := Y i 0

def stop (π : Perm (Fin n)) (Y : Paths n j) (k : ℕ) (i : Fin n) := Y (path π i k) 0

def cheap (L h r H : ℝ) (π : Perm (Fin n)) (Y : Paths n j) (k : ℕ) (i : Fin n) :=
  hazard L h r k (start Y i) Y ≤ H ∧ hazard L h r k (stop π Y k i) Y ≤ H

def Fits (L h R r s H : ℝ) (o : Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) (i : Fin n) :=
  k < (orbit π i).card ∧ torusNorm L (start Y i-o) < 2*R ∧
    torusNorm L (stop π Y k i-start Y i) < s ∧
    (∀ t : Fin k, ∀ u, torusNorm L (Y (path π i t.val) u-start Y i) ≤ s) ∧ cheap L h r H π Y k i

def Spaced (L b : ℝ) (π : Perm (Fin n)) (Y : Paths n j) (k : ℕ) (i l : Fin n) :=
  b ≤ torusNorm L (start Y l-start Y i) ∧ b ≤ torusNorm L (stop π Y k l-stop π Y k i)

def Many (L h R r s H b N : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :=
  ∃ S : Finset (Fin n), N ≤ S.card ∧ ∀ i ∈ S,
    (∃ a, Fits L h R r s H (O a) k π Y i) ∧ ∀ l ∈ S, i ≠ l → Spaced L b π Y k i l

lemma near {o : Space} (hi : Fits L h R r s H o k π Y i) (hs : s ≤ R) :
    torusNorm L (stop π Y k i-o) < 3*R := by
  linarith [triangle L (stop π Y k i) (start Y i) o,hi.2.1,hi.2.2.1]

end Bulk.Gate
