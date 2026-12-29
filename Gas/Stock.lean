module

public import BoseGas2D.Gas.ChoicePerm
public import BoseGas2D.Gas.ChoicePlaced
public import BoseGas2D.Gas.ChoiceFold

/-! # Counting the possible labels at an endpoint without counting a permutation twice -/

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Choice
open Planar

variable {N M : ℕ} [NeZero N]

/-- Number of placed labels in a cell. -/
def stock (m : Mask N) (c : Coins N M) (b : Vertex N) : ℝ≥0∞ :=
  ((univ.filter fun k : Kept m M => cellOf c k = b).card : ℝ≥0∞)

theorem stock_eq {m : Mask N} {c c' : Coins N M}
    (h : divergence (current m c) = divergence (current m c')) (b : Vertex N) :
    stock m c b = stock m c' b := by
  have h1 := card_cellOf m c b
  rw [h, ← card_cellOf m c' b] at h1
  exact congrArg Nat.cast (Int.ofNat_inj.mp h1)

def pointed (m : Mask N) (b : Vertex N) (w : Coins N M → ℝ≥0∞) (c : Coins N M) :=
  stock m c b * w c

theorem point_perm {m : Mask N} {c c' : Coins N M} {b b' : Vertex N}
    (h : divergence (current m c') = divergence (current m c) + Pi.single b 1 - Pi.single b' 1)
    (hp : stock m c b ≠ 0) :
    ∃ j : Kept m M, cellOf c j = b ∧
      ∃ π : Equiv.Perm (Kept m M), ∀ k, Function.update (cellOf c) j b' (π k) = cellOf c' k := by
  by_cases hb : b = b'
  · subst b'
    obtain ⟨π,hπ⟩ := exists_perm_of_divergence_eq (m := m) (c := c) (c' := c') (by simpa using h)
    have hne : (univ.filter fun k : Kept m M => cellOf c k = b).Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero (fun he => hp (by rw [stock,he,Nat.cast_zero])))
    obtain ⟨j,hj⟩ := hne
    have hh := (mem_filter.mp hj).2
    refine ⟨j,hh,π,fun k => ?_⟩
    rw [← hπ,← hh,Function.update_eq_self]
  exact exists_perm_of_divergence_add hb h

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Zero ι]

theorem stock_oneFold_le {s r₀ : ℝ} {P : Vertex N → Set Plane} {f : ι → Plane → ℝ≥0∞}
    {m : Mask N} {κ : Kept m M ↪ ι} {c : Coins N M} {b : Vertex N} {j : Kept m M}
    {Q : Kept m M → Fin 2 → ℤ} (π : Equiv.Perm (Kept m M))
    (he : ∀ k, cellOf c k = boxClass N (Q (π k))) (hj : boxClass N (Q j) = b) (Y : ι → Plane) :
    stock m c b * oneFold (N * s) (exclusionDensity (N * s) r₀ (placed s P κ f Q)) (κ j) Y ≤
      fold (N * s) (exclusionDensity (N * s) r₀ (placed s P κ f Q)) Y := by
  let A := univ.filter fun k : Kept m M => cellOf c k = b
  refine le_trans (le_of_eq ?_) (sum_oneFold_le _ _ (π.toEmbedding.trans κ) A Y)
  rw [stock,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun k hk => ?_
  have hkj := (he k).symm.trans (((mem_filter.mp hk).2).trans hj.symm)
  have hswap : ∀ l, boxClass N (Q l) = boxClass N (Q ((Equiv.swap j (π k)) l)) := by
    intro l
    by_cases hj' : l = j
    · rw [hj',Equiv.swap_apply_left,hkj]
    by_cases hk' : l = π k
    · rw [hk',Equiv.swap_apply_right,hkj]
    rw [Equiv.swap_apply_of_ne_of_ne hj' hk']
  obtain ⟨σ,u,h1,hσ,-⟩ := exists_relabel (s := s) (P := P) (κ := κ) (f := f)
    Q Q (Equiv.swap j (π k)) hswap
  have hh := oneFold_relabel (κ j) σ u (fun y => h1 _ r₀ rfl y)
  rw [hσ, Equiv.swap_apply_left] at hh
  exact congrFun hh Y

end BoseGas2D.Gas.Choice
