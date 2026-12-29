module

public import BoseGas2D.Model

/-! # Ranked cycle masses and the independent stick-breaking law -/

@[expose] public section
noncomputable section

open Equiv MeasureTheory
open BoseGas2D.Gas (orbit)

namespace Bulk

def sortedFractions {ι : Type} (w : ι → ℝ) (j : ℕ) := sSup (insert 0 {r : ℝ |
  ∃ S : Finset ι, j < S.card ∧ ∀ i ∈ S, r ≤ w i})
def cycleFractions {n : ℕ} (π : Perm (Fin n)) := sortedFractions (fun C : Finset (Fin n) =>
  ((Finset.univ.filter (fun i => orbit π i = C)).card:ℝ) / n)
def stickFractions (u : ℕ → unitInterval) := sortedFractions (fun j : ℕ =>
  (u j:ℝ) * ∏ i ∈ Finset.range j, (1-(u i:ℝ)))
def stickLaw := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

end Bulk
