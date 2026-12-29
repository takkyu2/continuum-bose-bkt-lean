module

public import Bulk.PillarBends

/-! # Connect every intervening vertex to the same base point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def road (R : ℕ) (A : Point → Prop) (p q : Cell K) (x : Point) :=
  tube R A .x p.2.1 p.2.2 x ∨ tube R A .y p.2.2 q.1 x ∨ tube R A .z q.1 q.2.1 x

lemma road_safe {p q : Cell K} {x : Point} (h : road R A p q x) : x ∈ grid K R ∧ A x := by
  rcases h with h|h|h <;> exact safe h

lemma usable_road {p q : Cell K} (h : q ∈ Targets R M A p) :
    Usable R M A p ∧ Usable R M A (first p q) ∧ Usable R M A (last p q) ∧ Usable R M A q := by
  have hs := (mem_filter.mp h).2
  unfold toll at hs
  have hp := cost_nn (R:=R) (M:=M) (A:=A) p
  have hx := cost_nn (R:=R) (M:=M) (A:=A) (first p q)
  have hy := cost_nn (R:=R) (M:=M) (A:=A) (last p q)
  have hq := cost_nn (R:=R) (M:=M) (A:=A) q
  exact ⟨usable (by linarith),usable (by linarith),usable (by linarith),usable (by linarith)⟩

lemma road_end {p q : Cell K} (h : q ∈ Targets R M A p) (a : Cell R) :
    road R A p q (tile q a) :=
  Or.inr (Or.inr (Or.inl ⟨q.2.2,(usable_road h).2.2.2.1,a,rfl⟩))

lemma road_cost (s : Sizes K R M) (hD : ∀ z, 0 ≤ D z) (hf : Local (fun z => z ∈ I) f D)
    {p q : Cell K} (h : q ∈ Targets R M A p)
    (hi : ∀ z, road R A p q z → z ∈ I)
    {x : Point} (hx : road R A p q x) (a : Cell R) :
    (f (tile p a) - f x)^2 ≤ 2268*R*(M+1:ℝ) * ∑ z ∈ grid K R, D z := by
  obtain ⟨hp,h₁,h₂,hq⟩ := usable_road h
  have ha : tube R A .x p.2.1 p.2.2 (tile p a) := Or.inl ⟨p.1,hp.1,a,rfl⟩
  have hb : tube R A .x p.2.1 p.2.2 (tile (first p q) a) := Or.inl ⟨q.1,h₁.1,a,rfl⟩
  have hc : tube R A .y p.2.2 q.1 (tile (first p q) a) := Or.inl ⟨p.2.1,h₁.1,a,rfl⟩
  have hd : tube R A .y p.2.2 q.1 (tile (last p q) a) := Or.inl ⟨q.2.1,h₂.1,a,rfl⟩
  have he : tube R A .z q.1 q.2.1 (tile (last p q) a) := Or.inl ⟨p.2.2,h₂.1,a,rfl⟩
  have h0 : 0 ≤ ∑ z ∈ grid K R, D z := sum_nonneg fun _ _ => hD _
  have hx' (z) (hz : tube R A .x p.2.1 p.2.2 z) :=
    tube_cost s (hp.2 .x) hD hf (fun y hy => hi y (Or.inl hy)) ha hz
  have hy' (z) (hz : tube R A .y p.2.2 q.1 z) :=
    tube_cost s (h₁.2 .y) hD hf (fun y hy => hi y (Or.inr (Or.inl hy))) hc hz
  have hz' (z) (hz : tube R A .z q.1 q.2.1 z) :=
    tube_cost s (h₂.2 .z) hD hf (fun y hy => hi y (Or.inr (Or.inr hy))) he hz
  have hnn : 0 ≤ (R:ℝ)*(M+1:ℝ)*∑ z ∈ grid K R, D z := by positivity
  rcases hx with hh|hh|hh
  · linarith only [hx' _ hh,hnn]
  · linarith only [hx' _ hb,hy' _ hh,hnn,two_step (f (tile p a)) (f (tile (first p q) a)) (f x)]
  · linarith only [hx' _ hb,hy' _ hd,hz' _ hh,
      three_step (f (tile p a)) (f (tile (first p q) a)) (f (tile (last p q) a)) (f x)]

end Bulk.Pillars
