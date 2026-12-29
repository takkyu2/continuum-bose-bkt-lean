module

public import Bulk.PillarLoad

/-! # Connected tiles and intact tracks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def tube (R : ℕ) (A : Point → Prop) (d : Axis) (t u : Fin K) (x : Point) : Prop :=
  (∃ i : Fin K, Clean R A (atLine d i t u) ∧ ∃ a : Cell R, x = tile (atLine d i t u) a) ∨
  (∃ w : Lane R, Clear A d t u w ∧ ∃ l, x = track d t u w l)

lemma safe {x : Point} (h : tube R A d t u x) : x ∈ grid K R ∧ A x := by
  rcases h with ⟨i,hi,a,rfl⟩|⟨w,hw,l,rfl⟩
  · exact ⟨tile_mem _ _,hi a⟩
  · exact ⟨in_track _ _ _ _ _,hw l⟩

lemma tile_energy (hD : ∀ x, 0 ≤ D x) (hf : Local (fun x => x ∈ I) f D)
    {p : Cell K} (hi : ∀ a : Cell R, tile p a ∈ I) (i j : Cell R) :
    (f (tile p i) - f (tile p j))^2 ≤ 18 * R * ∑ x ∈ grid K R, D x := by
  have hs (d : Axis) (a b c e : Fin R) :
      (f (tile p (atLine d a c e)) - f (tile p (atLine d b c e)))^2 ≤
      2*R*∑ x ∈ grid K R, D x := by
    refine le_trans (line (f:=fun r => f (tile p (atLine d r c e)))
      (D:=fun r => D (tile p (atLine d r c e))) (fun _ => hD _) ?_ b a)
      (mul_le_mul_of_nonneg_left ((line_le (D:=fun r => D (tile p r)) (fun _ => hD _) d c e).trans
        (at_most hD p)) (by positivity))
    intro r s hrs
    have he : tile p (atLine d r c e)+step d = tile p (atLine d s c e) := axis_add _ _ hrs
    rw [← he]
    exact hf _ _ (hi _) (by rw [he];apply hi)
  rcases i with ⟨x,y,z⟩
  rcases j with ⟨a,b,c⟩
  have hx := hs .x x a y z
  have hy := hs .y y b z a
  have hz := hs .z z c a b
  simp only [atLine] at hx hy hz
  linarith only [hx,hy,hz,three_step (f (tile p (x,y,z))) (f (tile p (a,y,z)))
    (f (tile p (a,b,z))) (f (tile p (a,b,c)))]

end Bulk.Pillars
