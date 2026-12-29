module

public import Bulk.LobbyExpense
public import Bulk.JunctionBoxes
public import Bulk.JunctionSpace

/-! # Tightening the spacing and relaxing the exposure threshold -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
variable {κ₀ : ℝ}
open Foyer
variable {g₀ : ℕ} {d₀ : ℝ}


lemma more {H' b' : ℝ} (hH : H ≤ H') (hb : b' ≤ b)
    (L h R r s D : ℝ) (z : Space) (k : ℕ) (π : Perm (Fin n))
    (Y : Paths n j) (W : Finset (Fin n)) :
    Road.strong L h R r s H b D z k π Y W ⊆ Road.strong L h R r s H' b' D z k π Y W := by
  intro i hi
  obtain ⟨_,⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,h₇,h₈,h₉,h₁₀⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,⟨h₁,h₂,h₃,h₄,h₅.trans hH,h₆.trans hH⟩,h₇,
    fun l hl hne => le_trans (by linarith) (h₈ l hl hne),
    fun l hl hne => le_trans (by linarith) (h₉ l hl hne),h₁₀⟩

lemma reduce {H' b' : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hH : H ≤ H') (hb : b' ≤ b)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (T R r s D M : ℝ) (O : Fin m → Space) (k n j : ℕ) :
    sample hv hL T n j (Road.bill L (Porch.tick T j) R r s H' b' D M α O k) ≤
    sample hv hL T n j (Road.bill L (Porch.tick T j) R r s H b D M α O k) := by
  refine mul_le_mul_right (lintegral_mono fun P => sum_le_sum fun π _ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
  refine (Sail.law ha ha').chance_mono ?_
  intro W hw l
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card
    (more hH hb L (Porch.tick T j) R r s D (O l) k π P W))) (hw l)

lemma funds {H' ζ' : ℝ} (he : Junction.Funds hv d T A X H D α ζ y₀ c k)
    (hd : 0 < d) (hd' : d ≤ (1/ζ)^2) (hζ : 0 < ζ)
    (hH : H ≤ H') (hb : ζ' ≤ ζ) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    Junction.Funds hv d T A X H' D α ζ' y₀ c k := by
  obtain ⟨b,h₁,h₂,h₃⟩ := Junction.spacing hζ hd hd'
  unfold Junction.Funds at he ⊢
  filter_upwards [he] with L h hL n m O b' r hn hn' hm hb₀ _ he' hr hs hw
  have hbb : b' ≤ b := by
    by_contra! h₄
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h₄ h₁.le (by decide : 3 ≠ 0)) hd).not_ge
      (by rw [h₃,he'];exact hb)
  filter_upwards [h hL n m O b r hn hn' hm h₁ h₂ h₃ hr hs hw] with j hj
  exact (reduce hv hL hH hbb ha ha' _ _ _ _ _ _ _ _ _ _).trans hj

end Bulk.Lobby
