module

public import Bulk.PillarMargin
public import Bulk.RouteBound

/-! # A deterministic alternative for the double shuffle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route

open Block Wire Classical Filter
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j k l t : ℕ} {p r : ℝ}

def height (t : ℕ) := 14*t + 8*t

def Program (b m t : ℕ) := 0 < t ∧ ∃ J a p q K, m = 2^(6*J) ∧ Net.Plan b J a p q K ∧
    Net.Guard b m K (8*t) (14*t) (2 * Net.pinsAt K (8*t)) a p q (Pillars.span b t)

lemma programs : ∃ b m, Calibrated b m ∧ ∀ᶠ t : ℕ in atTop, Program b m t := by
  obtain ⟨b,J,a,p,q,K,h⟩ := Net.engine
  refine ⟨b,_,⟨J,a,p,q,K,h.plan,rfl⟩,?_⟩
  filter_upwards [h.guard,eventually_gt_atTop 0] with t h' ht
  exact ⟨ht,J,a,p,q,K,rfl,h.plan,h'⟩

def clear (b t : ℕ) (M : Mask) :=
  1024 * ∑ x ∈ descend b (14*t) 0, Pillars.loss (M (8*t)) x ≤ (b:ℝ)^(23*t) ∧
  64 * Net.drain b M (14*t) (8*t) ≤ vol b (height t)

def stake (b m t : ℕ) := (m:ℝ) * vol b (height t) / 128

lemma Program.power [Nonempty ι] (hp : Program b m t)
    (X : ι → Point) (π : Perm ι) (c : ι → Paint) (h : clear b t (adopted b m X c)) :
    stake b m t ≤ Route.power π (send X c) (receive X π c) := by
  obtain ⟨ht,J,a,p,q,K,rfl,hh,hg⟩ := hp
  obtain ⟨G,he,hw⟩ := realization b (by positivity : 0 < (2:ℕ)^(6*J)) X π c
  rw [← he] at h
  obtain ⟨C,hc⟩ := Pillars.scaled ((show 2 ≤ 24 by decide).trans hh.budget.wide.size) ht h.1
  have h1 := hg.peak (G := G) hc h.2 (hh.enough G _)
  rw [hw,route_eval] at h1
  have h2 := (shuffle_unit (send X c)).mono (fun α =>
    (shuffle_unit (receive X π c)).mono fun β =>
      doubled_count π α β (Net.winner G (doubled π α β) Finset.univ))
  simp_rw [avg_left] at h2
  unfold stake height Route.power
  unfold Net.peak Net.cap at h1
  linarith only [h1,h2]

end Bulk.Route
