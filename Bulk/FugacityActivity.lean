module

public import Bulk.FugacityUniform

/-! # Convergence of the canonical one-particle activity without a regularity hypothesis -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag AddOne
open scoped ENNReal
variable {x z q D : ℝ}

lemma selectors (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (hq : z < q) :
    ∃ D : ℝ, x < D ∧ ∃ B : ℕ, D < ∑ i ∈ range B, vacuum (i+1) * q^(i+1) := by
  rcases lt_or_ge 1 q with h | h
  · exact ⟨x+1,by linarith, above_one (by positivity) h⟩
  have hl := strict hz.le hq h
  have hm := strict hz.le (hq.trans_le h) le_rfl
  rw [at_one, he] at hm
  have h' : x ≤ critical := le_of_not_gt fun hf => hm.not_ge (min_eq_right hf.le).ge
  rw [he,min_eq_left h'] at hl
  obtain ⟨D,hD,hd⟩ := exists_between hl
  exact ⟨D,hD,obstacle (hz.trans hq).le h hd⟩

lemma activity_lim (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) : Tendsto Trial.ratio (near x) (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hb hz)
    have hq₀ := (max_lt_iff.mp hq).2
    have hs := strict hq₀.le hq' h1
    rw [he] at hs
    obtain ⟨y,hy,hy'⟩ := exists_between (hs.trans_le (min_le_left _ _))
    obtain ⟨δ,hδ,ht⟩ := floor_all (show 0 < x+1 by positivity) hq₀ (hq'.trans_le h1)
      (max_lt_iff.mp hq).1 hy
    filter_upwards [legal,weak.eventually_le_const hδ,period_lim.eventually ht,
       dense.eventually_const_le hy', dense.eventually_le_const (by linarith : x < x+1)]
      with p hp hi ht hl hu
    have hL := one_pos.trans_le hp.2
    exact ht _ _ hp.1 hi hl ((div_le_iff₀ (by positivity : 0 < p.L^3)).mp hu)
  · intro b hb
    obtain ⟨q,hq,hq'⟩ := exists_between hb
    obtain ⟨D,hD,h⟩ := selectors hx hz h1 he hq
    obtain ⟨δ,hδ,ht⟩ := cap_all (hx.trans hD) (hz.trans hq) h
    filter_upwards [legal,weak.eventually_le_const hδ,period_lim.eventually ht,
      dense.eventually_le_const hD] with p hp hi ht hu
    have hL := one_pos.trans_le hp.2
    exact (ht _ _ hp.1 hi ((div_le_iff₀ (by positivity : 0 < p.L^3)).mp hu)).trans_lt hq'

lemma segment_lim (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (i : ℕ) :
    Tendsto (fun p => partZ p.v p.L (p.n-i) / partZ p.v p.L (p.n+1)) (near x)
      (𝓝 (z^(i+1))) := by
  have ht := activity_lim hx hz h1 he
  induction i with
  | zero => rw [Nat.zero_add,pow_one]; exact ht
  | succ i ih =>
    rw [pow_succ']
    refine ((ht.comp (shift hx (i+1))).mul ih).congr' ?_
    filter_upwards [legal,many hx (i+1)] with p hp hi
    have hp' := partZ_pos hp.1 (one_pos.trans_le hp.2) (p.n-i)
    simp only [Function.comp_apply, Trial.reduce, Trial.ratio, step,
      show p.n-(i+1)+1 = p.n-i by omega]
    field_simp

end Bulk.Fugacity
