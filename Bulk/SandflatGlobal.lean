module

public import Bulk.SandflatMean

/-! # A single packing on the whole torus at each time slice -/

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

lemma bound (L R b : ℝ) (O : Fin m → Space) (W : Vec Space n) :
    penalty L R b O W ≤ (m:ℝ≥0∞) * n := by
  refine (sum_le_sum (g:=fun _ => (n:ℝ≥0∞)) (fun i _ => ?_)).trans_eq (by simp)
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((sub_le_self _ (Rush.rank_nn _ _ _ _ _)).trans ?_)
  rw [Rush.num_card]
  exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin n).le)

def Covers (L b : ℝ) (F : Vec Space n → ℝ≥0∞) :=
  ∀ W, ∃ J : Finset (Fin n), Spaced L b J W ∧ (Jᶜ.card:ℝ≥0∞) ≤ F W

def Sparse (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (b ε : ℝ) (n : ℕ) :=
  ∃ F : Vec Space n → ℝ≥0∞, Measurable F ∧ Covers L b F ∧ ∀ᶠ j : ℕ in atTop, ∀ w : Fin (j+1),
    part (mesh hv hL hT j) n (Porch.slice F w) ≤ ENNReal.ofReal (ε*n) * Z (mesh hv hL hT j) n

lemma slice (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Vec Space n → ℝ≥0∞} (hf : Measurable F) (w : Fin (j+1)) :
    part (mesh hv hL hT j) n (Porch.slice F w) =
      part (mesh hv hL hT j) n (Quay.lift (fun _ => F)) := by
  rw [sample hv hL hT (Porch.slice_meas hf w),
    sample hv hL hT (F:=Quay.lift (fun _ => F)) (fun _ => hf.comp (Anchor.head_meas n j))]
  exact Porch.uniform hv hL T hf _

lemma spread (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ha : 0 < A) (hx : 0 < x) (hn : 0 < n)
    (hnet : Net L R O) (hb : b ≤ R) (hR : 0 < R) (he : 0 < ε) (ht : 2*(m*x) ≤ ε*n)
    (hc : ∀ o, Reed.moment v L T A (Fen.shortage L R b (fun _ : Fin 1 => o)) n ≤
      fac (A*x)*Surf.Z v L T n) :
    Sparse hv hL hT b ε n := by
  let F := penalty L R b O (n:=n)
  have hf : Measurable F := penalty_meas ..
  have hm : Tide.trace hv hL hT (fun _ => F) ≤ ENNReal.ofReal (ε*n/2) * Surf.Z v L T n := by
    exact (combine hv hL hT (O:=O) (fun i => one hv hL hT ha hx.le (hc (O i)))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  refine ⟨F,hf,select hnet hb hR,?_⟩
  filter_upwards [obs hv hL hT (fun _ => hf) (fun _ => bound L R b O)
    (ENNReal.mul_ne_top (by simp) (by simp)) (by positivity) hm] with j hj
  intro w
  rw [slice hv hL hT hf w]
  rw [show 2*(ε*n/2)=ε*n by ring] at hj
  exact hj

theorem global_bound (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) :
    ∃ B d₀ δ : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < δ ∧ ∀ d T b : ℝ,
    0 < d → d ≤ d₀ → B*d ≤ 1 → B*d ≤ T → critical*(√T)^3 ≤ d → 0 < b → d*b^3 ≤ δ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n : ℕ), d*L^3 ≤ 2*n → (n:ℝ) ≤ d*L^3 →
      Sparse hv hL hT b ε n := by
  obtain ⟨B,H,hB,hH,hs⟩ := Returns.bound hv hi
  obtain ⟨d₀,δ,h₀,hδ,h⟩ := hs H (ε/2048) le_rfl (by positivity)
  refine ⟨B,d₀,min δ 1,hB,h₀,by positivity,?_⟩
  intro d T b hd hd₀ hd' ht hc hb hb'
  let R := H/√d
  have h₁ : 0 < H := by linarith
  have hR : 0 < R := by unfold R;positivity
  have h₂ : d ≤ 1 := (le_mul_of_one_le_left hd.le hB).trans hd'
  have h₃ : b ≤ R := by
    have h₄ : 1 ≤ d*R^3 := by
      unfold R
      rw [Marsh.cubed hd,one_le_div (by positivity)]
      exact (Real.sqrt_le_one.mpr h₂).trans (one_le_pow₀ (by linarith))
    have h₅ := le_of_mul_le_mul_left ((le_min_iff.mp hb').2.trans h₄) hd
    exact le_of_not_gt fun he => (not_lt_of_ge h₅) (by gcongr)
  filter_upwards [h d T hd hd₀ hd' ht hc,eventually_ge_atTop R] with L hp hRL
  intro hL hT n hn hn'
  have hn₀ : 0 < n := by
    by_contra! he
    have ht : (n:ℝ) ≤ 0 := by exact_mod_cast he
    linarith [show 0 < d*L^3 by positivity]
  obtain ⟨m,O,hnet⟩ := net hR hRL
  have hh (o : Space) := hp n 1 (fun _ => o) b hn' Nat.one_pos hb (le_min_iff.mp hb').1
    (by intro p;simp only [Fin.sum_univ_one,Lagoon.disk];split <;>simp)
  simp only [Nat.cast_one,one_mul] at hh
  refine spread hv hL hT (by positivity) (by positivity) hn₀ hnet h₃ hR he ?_ hh
  have h₄ := mul_le_mul_of_nonneg_left hnet.size (mul_pos he hd).le
  linarith only [h₄,mul_le_mul_of_nonneg_left hn he.le]

end Bulk.Sandflat
