module

public import Bulk.FugacityLower

/-! # Uniform thermal parameters and finite shifts of particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag AddOne
open scoped ENNReal
variable {x z q D : ℝ}

structure Trial where
  v : Space → ℝ≥0∞
  L : ℝ
  n : ℕ

def Trial.density (p : Trial) := ((p.n+1:ℕ):ℝ) / p.L^3

def Trial.reduce (p : Trial) (i : ℕ) : Trial := ⟨p.v,p.L,p.n-i⟩

def Trial.ratio (p : Trial) := step (partZ p.v p.L) p.n

/-- Uniform thresholds, independent of the shape of the potential. -/
def near (x : ℝ) : Filter Trial where
  sets := {s | ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ p : Trial, IsRepulsive p.v → K ≤ p.L → strength p.v ≤ δ →
      |p.density-x| ≤ δ → p ∈ s}
  univ_sets := ⟨1,1,one_pos,le_rfl,fun _ _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨δ,K,hδ,hK,h⟩ hu
    exact ⟨δ,K,hδ,hK,fun p hp hl hi hd => hu (h p hp hl hi hd)⟩
  inter_sets := by
    rintro _ _ ⟨δ,K,hδ,hK,h⟩ ⟨η,M,hη,_,g⟩
    refine ⟨min δ η,max K M,lt_min hδ hη,hK.trans (le_max_left _ _),?_⟩
    intro p hv hL hi hd
    obtain ⟨hk,hm⟩ := max_le_iff.mp hL
    obtain ⟨hi,hj⟩ := le_min_iff.mp hi
    obtain ⟨hd,he⟩ := le_min_iff.mp hd
    exact ⟨h p hv hk hi hd,g p hv hm hj he⟩

lemma uniform_iff {P : Trial → Prop} :
    (∀ᶠ p in near x, P p) ↔ ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
      ∀ p : Trial, IsRepulsive p.v → K ≤ p.L → strength p.v ≤ δ →
        |p.density-x| ≤ δ → P p := Iff.rfl

lemma legal : ∀ᶠ p in near x, IsRepulsive p.v ∧ 1 ≤ p.L :=
  uniform_iff.mpr ⟨1,1,one_pos,le_rfl,fun _ hv hl _ _ => ⟨hv,hl⟩⟩

lemma period_lim : Tendsto Trial.L (near x) atTop := by
  refine tendsto_atTop.2 (fun a => uniform_iff.mpr ⟨1,max 1 a, one_pos,le_max_left _ _,?_⟩)
  exact fun _ _ h _ _ => (max_le_iff.mp h).2

lemma weak : Tendsto (fun p => strength p.v) (near x) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => uniform_iff.mpr
    ⟨ε/2,1,half_pos hε,le_rfl,fun p _ _ hi _ => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (strength_nn _)]
  exact hi.trans_lt (half_lt_self hε)

lemma dense : Tendsto Trial.density (near x) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => uniform_iff.mpr
    ⟨ε/2,1,half_pos hε,le_rfl,fun p _ _ _ hd => ?_⟩
  rw [Real.dist_eq]
  exact hd.trans_lt (half_lt_self hε)

lemma many (hx : 0 < x) (i : ℕ) : ∀ᶠ p in near x, i ≤ p.n := by
  have hi := (tendsto_const_nhds (x:=(i:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (period_lim (x:=x)))
  filter_upwards [legal,hi.eventually (gt_mem_nhds (half_pos hx)),
    dense.eventually_const_le (half_lt_self hx)] with p hp h₁ h₂
  have hl := one_pos.trans_le hp.2
  have h : (i:ℝ) < ((p.n+1:ℕ):ℝ) :=
    (div_lt_div_iff_of_pos_right (by positivity : 0 < p.L^3)).mp (h₁.trans_le h₂)
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp h)

lemma reduce_density (hx : 0 < x) (i : ℕ) :
    Tendsto (fun p => (p.reduce i).density) (near x) (𝓝 x) := by
  have hi := (tendsto_const_nhds (x:=(i:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp (period_lim (x:=x)))
  have hh := (dense (x:=x)).sub hi
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [many hx i] with p hp
  simp only [Function.comp_apply,Trial.density,Trial.reduce,Nat.cast_add_one,Nat.cast_sub hp]
  ring

lemma shift (hx : 0 < x) (i : ℕ) :
    Tendsto (fun p : Trial => p.reduce i) (near x) (near x) := by
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨δ,K,hδ,hK,h⟩ := (uniform_iff (x:=x) (P:=fun p => p ∈ s)).mp hs
  filter_upwards [legal,period_lim.eventually (eventually_ge_atTop K), weak.eventually_le_const hδ,
    Metric.tendsto_nhds.mp (reduce_density hx i) δ hδ] with p hp hk hi hd
  rw [Real.dist_eq] at hd
  exact h (p.reduce i) hp.1 hk hi hd.le

end Bulk.Fugacity
