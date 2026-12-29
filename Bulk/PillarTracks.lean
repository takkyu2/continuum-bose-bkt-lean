module

public import Bulk.PillarTiles
public import Bulk.PillarDistance

/-! # Straight tracks in a column of tiles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

abbrev Lane (R : ℕ) := Fin R × Fin R

def track (d : Axis) (t u : Fin K) (w : Lane R) (l : Fin (K*R)) : Point :=
  atLine d l.val (R*t.val + w.1.val) (R*u.val + w.2.val)

lemma track_inj (d : Axis) (t u : Fin K) (w : Lane R) : Function.Injective (track d t u w) := by
  intro x y e
  exact Fin.ext ((atLine_inj d).mp e).1

lemma track_tile (d : Axis) (t u : Fin K) (w : Lane R) (i : Fin K) (r : Fin R) :
    track d t u w (finProdFinEquiv (i,r)) =
      tile (atLine d i t u) (atLine d r w.1 w.2) := by
  have e : (finProdFinEquiv (i,r)).val = r.val + R*i.val := rfl
  cases d <;> simp [track,tile,origin,child,atLine,e,add_comm]

lemma in_track (d : Axis) (t u : Fin K) (w : Lane R) (l : Fin (K*R)) :
    track d t u w l ∈ grid K R := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective l
  rw [track_tile]
  exact tile_mem _ _

lemma track_step (d : Axis) (t u : Fin K) (w : Lane R) {x y : Fin (K*R)}
    (he : x.val+1=y.val) : track d t u w x + step d = track d t u w y := by
  cases d <;> ext <;> simp [track,step,atLine,he]

lemma track_sum (F : Point → ℝ) (d : Axis) (t u : Fin K) :
    ∑ w : Lane R, ∑ l, F (track d t u w l) =
      ∑ i : Fin K, ∑ a : Cell R, F (tile (atLine d i t u) a) := by
  simp_rw [← Equiv.sum_comp (finProdFinEquiv (m:=K) (n:=R)) (fun l => F (track d t u _ l))]
  conv_lhs =>
    enter [2,w]
    rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← line_sum d (fun a => F (tile (atLine d i t u) a))]
  simp only [Lane,Fintype.sum_prod_type,track_tile]

end Bulk.Pillars
