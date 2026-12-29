module

public import Bulk.BraidMove
public import Bulk.BraidSource

/-! # Source-shuffled pair inequality, conditional on the painted assignment -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Braid
open Bulk.Block Bulk.Wire Classical Sum Bulk.Net Bulk.Net.Mosaic
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}
    {X : ι → Point} {c : ι → Paint} {d : Way} {u : ι → ι → ℝ} {K B ε : ℝ}


def poolAvg (X : ι → Point) (t : State ι) (f : State ι → ℝ) :=
  avg (shuffle (send X t.2)) fun α =>
    avg (shuffle (receive X t.1 t.2)) fun β => f (move α β t)

lemma pool_nn {f : State ι → ℝ} (h : ∀ t, 0 ≤ f t) (X : ι → Point) (t : State ι) :
    0 ≤ poolAvg X t f :=
  (shuffle_unit _).nonneg fun _ => (shuffle_unit _).nonneg fun _ => h _

def tax (b m j : ℕ) (ε K B : ℝ) :=
  B^2 * (1/2 + Mosaic.charge m) + 2*B*K * ((2*ε + Mosaic.charge m) * vol b j)

lemma tax_nn (hε : 0 ≤ ε) (hK : 0 ≤ K) (hB : 0 ≤ B) (b m j : ℕ) :
    0 ≤ tax b m j ε K B := by
  unfold tax Mosaic.charge vol
  positivity

lemma calibrated (h : Refined b m ε) : Calibrated b m := by
  obtain ⟨J,a,p,q,k,hp,hm,_⟩ := h
  exact ⟨J,a,p,q,k,hp,hm⟩

lemma point [Nonempty ι] (he : Refined b m ε) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hu : Pay u) {t : State ι} (hl : Located b j X t.2 d K) :
    B * poolAvg X t (income u d) ≤
      poolAvg X t (pairs u d) + tax b m j ε K B + B*K * (4 * Route.deficit b m j X t.2) := by
  obtain ⟨G,h₁,h₂,h₃,h₄⟩ := sourced b (calibrated he).mpos X t.1 t.2
  have hs := (tickets h₃ h₄ hu hl).compare he hk hb
  have heq : skipped G j 0 = Route.deficit b m j X t.2 := by
    rw [skipped,sites,h₁,← Route.deficit_eq b m j X t.2,size,add_sub_cancel_right]
  rw [h₂,route_eval,route_eval,heq] at hs
  simp only [income_move u d t] at hs
  have h₂' := (shuffle_unit (send X t.2)).mono fun α =>
    (shuffle_unit (receive X t.1 t.2)).mono fun β => hu.pairs_move d t α β
  unfold tax poolAvg
  linarith only [hs,h₂']

end Bulk.Route.Braid
