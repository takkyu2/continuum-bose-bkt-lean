module

public import Bulk.BreakersTotal
public import Bulk.ReturnsBound

/-! # From local packing losses to a single separated subfamily -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sandflat
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Cove (Vec)
open Surfside (Spaced)
open Breakers (Z)
open Rush (rank num)
open Shoal (Inside)
variable {J J' : Finset (Fin n)} {A₀ α₀ χ ξ γ ζ : ℝ} {W : Vec Space n}

structure Net (L R : ℝ) (O : Fin m → Space) : Prop where
  covers : ∀ x, ∃ i, torusNorm L (x-O i) ≤ R/2
  size : m*R^3 ≤ 512*L^3

lemma boxes (hR : 0 < R) (hL : R ≤ L) :
    ∃ k : ℕ, 0 < k ∧ 2*(L/k) ≤ R/2 ∧ (k:ℝ)^3*R^3 ≤ 512*L^3 := by
  have hl := hR.trans_le hL
  let k := ⌈4*L/R⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hf : 4*L/R ≤ k := Nat.le_ceil _
  have hu : (k:ℝ)*R ≤ 8*L := by
    have he : (k:ℝ) ≤ 8*L/R := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*L/R)).le.trans ?_
      rw [div_add_one hR.ne',div_le_div_iff_of_pos_right hR]
      linarith
    exact (le_div_iff₀ hR).mp he
  refine ⟨k,hk,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hR).mp hf]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hu 3).trans_eq (by ring)

lemma near (hk : 0 < k) (hL : 0 < L) (h : boxOf L k x₀ = boxOf L k x₁) :
    torusNorm L (x₀-x₁) ≤ 2*(L/k) := by
  have he : (k:ℝ)*(L/k) = L := by field_simp
  have hb := Survive.near_of_boxOf hk (show 0 < L/k by positivity) (x:=x₀) (x':=x₁)
    (by rwa [he])
  rwa [he] at hb

lemma net (hR : 0 < R) (hL : R ≤ L) :
    ∃ (m : ℕ) (O : Fin m → Space), Net L R O := by
  classical
  obtain ⟨k,hk,he,hc⟩ := boxes hR hL
  have : NeZero k := ⟨hk.ne'⟩
  let A := Fin 3 → ZMod k
  let e : Fin (k^3) ≃ A := (Fintype.equivFinOfCardEq
    (show Fintype.card A = k^3 by simp [A,ZMod.card])).symm
  have hf (b : A) : ∃ y, ∀ x, boxOf L k x = b → boxOf L k x = boxOf L k y := by
    by_cases h : ∃ y, boxOf L k y = b
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ hx => hx.trans hy.symm⟩
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose f hf using hf
  refine ⟨k^3,f ∘ e,?_,by rwa [Nat.cast_pow]⟩
  exact fun x => ⟨e.symm (boxOf L k x), (near hk (hR.trans_le hL)
    (hf _ x (e.apply_symm_apply _).symm)).trans he⟩

def missing (L R b : ℝ) (o : Space) (W : Vec Space n) :=
  num L R o W - rank L R b o W

def penalty (L R b : ℝ) (O : Fin m → Space) (W : Vec Space n) :=
  ∑ i, ENNReal.ofReal (missing L R b (O i) W)

lemma missing_nn (L R b : ℝ) (o : Space) (W : Vec Space n) : 0 ≤ missing L R b o W :=
  sub_nonneg.mpr (Rush.rank_num ..)

lemma missing_meas (L R b : ℝ) (o : Space) (n : ℕ) : Measurable (missing L R b o (n:=n)) :=
  (Rush.num_meas L R o n).sub (Rush.rank_meas L R b o n)

lemma penalty_meas (L R b : ℝ) (O : Fin m → Space) (n : ℕ) :
    Measurable (penalty L R b O (n:=n)) :=
  measurable_fun_sum _ fun _ _ => (missing_meas _ _ _ _ _).ennreal_ofReal

lemma select (h : Net L R O) (hb : b ≤ R) (hR : 0 < R) (W : Vec Space n) :
    ∃ J : Finset (Fin n), Spaced L b J W ∧ (Jᶜ.card:ℝ≥0∞) ≤ penalty L R b O W := by
  classical
  choose U hu hr using fun i => Rush.attain L R b (O i) W
  let A i := Current.starts L (2*R) (O i) W
  let B i := A i \ U i
  have hf (i) : (B i).card = (A i).card - (U i).card :=
    card_sdiff_of_subset (fun w hw => mem_filter.mpr ⟨mem_univ w,(hu i w hw).1⟩)
  have hg (i) : (↑(B i).card : ℝ) = missing L R b (O i) W := by
    rw [missing,Rush.num_card,← hr,hf,Nat.cast_sub (card_le_card
      (show U i ⊆ A i from fun w hw => mem_filter.mpr ⟨mem_univ w,(hu i w hw).1⟩))]
  let D := univ.biUnion B
  have hh (w : Fin n) (hw : w ∈ Dᶜ) (i) (hi : torusNorm L (W w-O i) < 2*R) : w ∈ U i := by
    by_contra he
    exact mem_compl.mp hw (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,he⟩⟩)
  refine ⟨Dᶜ,?_,?_⟩
  · intro w hw z hz hwz
    by_contra! he
    obtain ⟨i,hi⟩ := h.covers (W z)
    have hw' := hh w hw i (by linarith [Cabin.triangle L (W w) (W z) (O i)])
    exact (not_le.mpr he) ((hu i z (hh z hz i (by linarith))).2 w hw' hwz.symm)
  rw [compl_compl]
  refine (Nat.cast_le.mpr (show D.card ≤ ∑ i, (B i).card from card_biUnion_le)).trans_eq ?_
  rw [Nat.cast_sum,penalty]
  exact sum_congr rfl fun i _ => by rw [← hg i,ENNReal.ofReal_natCast]

end Bulk.Sandflat
