module

public import Bulk.WarmWindow
public import Bulk.FugacityScale

/-! # A common free-energy comparison for all particle-number intervals -/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Bulk.Warm
open Fugacity AddOne

variable {v w : Space → ℝ≥0∞} {L T D ε : ℝ}

def difference (v w : Space → ℝ≥0∞) (L : ℝ) (n : ℕ) :=
  Real.log (partZ v L n) - Real.log (partZ w L n)

lemma one (hv : IsRepulsive v) (hw : IsRepulsive w) (hl : 0 < L) (n : ℕ)
    (h : step (partZ v L) n ≤ Real.exp ε * step (partZ w L) n) :
    difference v w L n - difference v w L (n+1) ≤ ε := by
  have hp := partZ_pos hv hl
  have hq := partZ_pos hw hl
  unfold step at h
  rw [← Real.log_le_log_iff (div_pos (hp _) (hp _)) (mul_pos (Real.exp_pos _) (div_pos (hq _) (hq _))),
    Real.log_mul (Real.exp_pos _).ne' (div_pos (hq _) (hq _)).ne',Real.log_exp,
    Real.log_div (hp _).ne' (hp _).ne',Real.log_div (hq _).ne' (hq _).ne'] at h
  unfold difference
  linarith

lemma telescope (f : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n)
    (h : ∀ i, i < n → f i - f (i+1) ≤ ε) : f m - f n ≤ ε * ((n:ℝ)-m) := by
  induction n,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.cast_succ]
    linarith [ih (fun i hi => h i (by omega)),h n (Nat.lt_succ_self _)]

lemma interval (D : ℝ) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
      ∀ (v w : Space → ℝ≥0∞) (L : ℝ) (m n : ℕ),
      IsRepulsive v → IsRepulsive w → K ≤ L → strength v ≤ δ → strength w ≤ δ →
      m ≤ n → (n:ℝ) ≤ D*L^3 →
      difference v w L m - difference v w L n ≤ ε * ((n:ℝ)-m) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := gap D he
  refine ⟨δ,K,hδ,hK,fun v w L m n hv hw hl hi hj hm hn => ?_⟩
  have hL := one_pos.trans_le (hK.trans hl)
  apply telescope _ hm
  intro i hu
  apply one hv hw hL i (h v w L i hv hw hl hi hj _)
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    ((Nat.cast_le.mpr (Nat.succ_le_of_lt hu)).trans hn)⟩

lemma pressure (D : ℝ) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
      ∀ (v : Space → ℝ≥0∞) (L : ℝ) (n : ℕ),
      IsRepulsive v → K ≤ L → strength v ≤ δ → (n:ℝ) ≤ D*L^3 →
      partZ 0 L n ≤ Real.exp (ε*n) * partZ v L n := by
  obtain ⟨δ,K,hδ,hK,h⟩ := interval D he
  refine ⟨δ,K,hδ,hK,fun v L n hv hl hi hn => ?_⟩
  have hL := one_pos.trans_le (hK.trans hl)
  have hh := h v 0 L 0 n hv zero_legal hl hi (by simpa using hδ.le) (Nat.zero_le _) hn
  rw [difference,empty v 0 L,sub_self,difference,Nat.cast_zero,sub_zero] at hh
  have hp := partZ_pos hv hL n
  have hq := partZ_pos zero_legal hL n
  rw [← Real.log_le_log_iff hq (mul_pos (Real.exp_pos _) hp),Real.log_mul
    (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  linarith

open Bulk.Normal in
theorem uniform_pressure {D ε : ℝ} (_hD : 0 < D) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ (v w : Space → ℝ≥0∞) (L T : ℝ) (m n : ℕ),
    IsRepulsive v → IsRepulsive w → 0 < T → K ≤ Real.sqrt T*L →
    Real.sqrt T * strength v ≤ δ → Real.sqrt T * strength w ≤ δ →
    m ≤ n → (n:ℝ) ≤ D*(Real.sqrt T*L)^3 →
    let G := fun j => Real.log (partitionFunction v L T j 0).re - Real.log (partitionFunction w L T j 0).re
    |G n - G m| ≤ ε * ((n:ℝ)-m) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := interval D he
  refine ⟨δ,K,hδ,hK,fun v w L T m n hv hw ht hl hi hj hm hn => ?_⟩
  let b := Real.sqrt T
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  have hL := pos_of_mul_pos_right (one_pos.trans_le (hK.trans hl)) hb.le
  have hs {u : Space → ℝ≥0∞} (hu : IsRepulsive u) (k : ℕ) :
      partZ (scaled u b) (b*L) k = (partitionFunction u L T k 0).re := by
    have hq := Dilate.partition hb hu (scaled_legal hu hb) (scaled_law hb u) hL ht
    rw [show b^2 = T from Real.sq_sqrt ht.le,div_self ht.ne'] at hq
    simp only [partZ,hq]
  have a := h _ _ (b*L) m n (scaled_legal hv hb) (scaled_legal hw hb) hl
    (by rwa [Normal.mass hv hb]) (by rwa [Normal.mass hw hb]) hm hn
  have c := h _ _ (b*L) m n (scaled_legal hw hb) (scaled_legal hv hb) hl
    (by rwa [Normal.mass hw hb]) (by rwa [Normal.mass hv hb]) hm hn
  unfold difference at a c
  rw [hs hv m,hs hw m,hs hv n,hs hw n] at a c
  dsimp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Bulk.Warm
