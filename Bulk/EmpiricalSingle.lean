module

public import Bulk.EmpiricalRate
public import Bulk.EmpiricalContract

/-! # Exponential concentration of the empirical mass at each fixed length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

abbrev Readout := ∀ n : ℕ, Perm (Fin (n+1)) → ℝ

def dev (p : Trial) (F : Readout) (ε : ℝ) :=
  boseMean p.v p.L 1 (p.n+1) (fun π _ => if ε ≤ F p.n π then 1 else 0)

def small (x : ℝ) (F : Readout) :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ p in near x,
    dev p F ε ≤ C * Real.exp (-c*p.L^3)

def delta (x z : ℝ) (i : ℕ) : Readout :=
  fun n π => |count (i+1) π / ((n+1:ℕ):ℝ) - law x z i|

lemma dev_bound {p : Trial} (hv : IsRepulsive p.v) (hL : 0 < p.L)
    (hx : 0 < x) (hε : 0 < ε)
    (hN : x/2 * p.L^3 ≤ ((p.n+1:ℕ):ℝ))
    (hη : 3*η ≤ ε*x/4) (i : ℕ)
    (hy : y = vacuum (i+1) * z^(i+1))
    (hd : |p.density*(y/x)-y| ≤ ε*x/4) :
    dev p (delta x z i) ε ≤
      low p.v p.L (i+1) (p.n+1) ((y-3*η)*p.L^3) +
      high p.v p.L (i+1) (p.n+1) ((y+3*η)*p.L^3) := by
  unfold dev low high avg
  rw [← Tag.add]
  refine Tag.mono hv hL one_pos fun π => ?_
  unfold delta law
  rw [← hy]
  dsimp only
  split
  · next h =>
    rcases convert_tail hx (pow_pos hL 3) hε hN hη hd h with h'|h'
    · rw [if_pos h']; split <;> norm_num
    · rw [if_pos h']; split <;> norm_num
  · split_ifs <;> norm_num

lemma single (hx : 0 < x) (hz : 0 < z) (h1 : z ≤ 1)
    (he : series z = min x critical) (i : ℕ) : small x (delta x z i) := by
  intro ε hε
  let y := vacuum (i+1) * z^(i+1)
  have hy : 0 < y := mul_pos (vacuum_pos (Nat.succ_pos i)) (by positivity)
  let η := min (y/2) (ε*x/12)
  have hη : 0 < η := by unfold η; positivity
  have hy' : η < y := (min_le_left _ _).trans_lt (half_lt_self hy)
  have hη' : 3*η ≤ ε*x/4 := by linarith [show η ≤ ε*x/12 from min_le_right _ _]
  obtain ⟨r,hr,hr',hl,hu⟩ := ratio_choice hη hy'
  obtain ⟨d,hd,ht⟩ := around hx hz h1 he i hη
  obtain ⟨c,hc,hb⟩ := budget hη hx hd (Nat.succ_pos i) hr hr'
  have hlim := (dense (x:=x)).mul_const (y/x)
  rw [mul_div_cancel₀ _ hx.ne'] at hlim
  have hV := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (period_lim (x:=x))
  refine ⟨c,2,hc,two_pos,?_⟩
  filter_upwards [legal,ht,hV.eventually hb, dense.eventually_const_le (half_lt_self hx),
    Metric.tendsto_nhds.mp hlim _ (by positivity : 0 < ε*x/4)]
    with p hp ht hm hn hd
  have hL := one_pos.trans_le hp.2
  have hN := (le_div_iff₀ (pow_pos hL 3)).mp hn
  rw [Real.dist_eq] at hd
  obtain ⟨m,h₁,h₂,h₃,h₄⟩ := hm
  have hk : m*(i+1) < p.n+1 := by exact_mod_cast h₃.trans_le hN
  obtain ⟨hlo,hup⟩ := two_sides hp.1 hL (pow_pos hL 3) hη hy' hr.le hl hu h₁ hk
    (fun M hM ha => ht M hM (ha.trans h₂))
  refine (dev_bound hp.1 hL hx hε hN hη' i rfl hd.le).trans ?_
  rw [two_mul]
  exact add_le_add (hlo.trans h₄) (hup.trans h₄)

end Bulk.Empirical
