module

public import Bulk.FlockAverage
public import Bulk.FlockCover
public import Bulk.FlockTop
public import Bulk.PillarProgram

/-! # The double shuffle has substantial rank r whenever the loss is small -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Flock

open Block Wire Route Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r b m t : ℕ} [NeZero r]

def ProgramR (r b m t : ℕ) := 0 < t ∧ ∃ J a p q K, m = 2^(6*J) ∧ Specs r b J a p q K ∧
    Net.Guard b m K (8*t) (14*t) (2 * Net.pinsAt K (8*t)) a p q (Pillars.span b t)

lemma lift_scaled (r : ℕ) [NeZero r] {V : Type*} (G : Net.Network (ι ⊕ ι) V b m) (π α β : Perm ι) :
    prize r G (doubled π α β) Finset.univ ≤ 2 * seed r * ranked r (β * π * α) := by
  rw [mul_assoc,ranked_eq]
  exact lift_rank r G π α β

lemma ProgramR.power [Nonempty ι] (hp : ProgramR r b m t)
    (X : ι → Point) (π : Perm ι) (c : ι → Paint) (h : clear b t (adopted b m X c)) :
    stake b m t ≤ powerR r π (send X c) (receive X π c) := by
  obtain ⟨ht,J,a,p,q,K,rfl,hh,hg⟩ := hp
  obtain ⟨G,he,hw⟩ := realization b (by positivity : 0 < (2:ℕ)^(6*J)) X π c
  rw [← he] at h
  obtain ⟨C,hc⟩ := Pillars.scaled ((show 2 ≤ 24 by decide).trans hh.engine.plan.budget.wide.size) ht h.1
  have h1 := quorum_rank r hg (G := G) hc h.2 (hh.reserve_le _) hh.tiny (hh.enough G _)
  rw [hw,route_eval] at h1
  have h2 := (shuffle_unit (send X c)).mono (fun α =>
    (shuffle_unit (receive X π c)).mono fun β =>
      lift_scaled r G π α β)
  simp_rw [avg_left] at h2
  apply le_of_mul_le_mul_left _ (seed_pos r)
  unfold stake height powerR
  unfold Net.cap at h1
  linarith only [h1,h2]

end Bulk.Flock
