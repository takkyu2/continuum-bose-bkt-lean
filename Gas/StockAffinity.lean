module

public import Gas.Reserve

/-! # Transporting a marked particle at either endpoint -/

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal

namespace BoseGas2D.Gas
open Planar

variable {N M : ℕ} [NeZero N]

/-- Lower score at two endpoints in a given erasure pattern. -/
def openScore (M : ℕ) (m : Mask N) (b b' : Vertex N) : ℝ :=
  if m (b,.east) = false ∧ m (b',.east) = false then M / 4 * currentAffinity (M-1) m b b' else 0

lemma openScore_nonneg (M : ℕ) (m : Mask N) (b b' : Vertex N) : 0 ≤ openScore M m b b' := by
  unfold openScore currentAffinity
  split_ifs
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  exact le_rfl

namespace Choice

theorem sum_pins {m : Mask N} {b : Vertex N} (hb : m (b,.east) = false)
    (w : Coins N M → ℝ≥0∞) (c : Coins N M) :
    ∑ j, pin (b,.east) j w c ≤ pointed m b w c := by
  let f : Fin M ↪ Kept m M := ⟨fun j => ⟨((b,.east),j),hb⟩,
    fun _ _ h => congrArg (fun k : Kept m M => k.val.2) h⟩
  have h : (univ.filter fun j => c (b,.east) j = false).map f ⊆
      univ.filter fun k : Kept m M => cellOf c k = b := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change endOf (b,.east) (c (b,.east) j) = b
    rw [(mem_filter.mp hj).2]; rfl
  have hc := card_le_card h
  rw [card_map] at hc
  unfold pin pointed stock
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hc) _

theorem sum_sectors_le {m : Mask N} {b : Vertex N} {w : Coins N M → ℝ≥0∞}
    (p : Fin M → Coins N M → ℝ≥0∞) (hp : ∀ c, ∑ j, p j c ≤ pointed m b w c) (d : Vertex N → ℤ) :
    ∑ j, sector m (p j) d ≤ sector m (pointed m b w) d := by
  unfold sector
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  split_ifs
  · exact hp _
  simp

open Classical in
theorem IsLocal.stock_affinity_le {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w) (b b' : Vertex N) :
    (∑ c, w c) * ENNReal.ofReal (openScore M m b b') ≤
      ∑ d ∈ univ.image fun l : Coins N M => divergence (current m₀ l),
        (sector m₀ (pointed m₀ b w) d *
          sector m₀ (pointed m₀ b' w) (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ) := by
  unfold openScore
  split_ifs with hh
  swap
  · simp
  obtain ⟨hb,hb'⟩ := hh
  cases M with
  | zero => simp
  | succ M =>
    let p (j : Fin (M+1)) := paired (b,.east) (b',.east) j w
    have hkeep (e : Edge N) (he : m e = false) : m₀ e = false := by
      cases h : m₀ e
      · rfl
      · simp [hm e h] at he
    have h1 (c : Coins N (M+1)) : ∑ j, p j c ≤ pointed m₀ b w c := by
      refine le_trans (sum_le_sum fun j _ => ?_) (sum_pins (hkeep _ hb) w c)
      simp only [p,paired,pin]
      split_ifs <;> simp
    have h2 (c : Coins N (M+1)) : ∑ j, p j c ≤ pointed m₀ b' w c := by
      refine le_trans (sum_le_sum fun j _ => ?_) (sum_pins (hkeep _ hb') w c)
      simp only [p,paired,pin]
      split_ifs <;> simp
    have h3 : (∑ c, w c) * ENNReal.ofReal ((M+1:ℕ) / 4 * currentAffinity M m b b') ≤
        ∑ j, (∑ c, p j c) * ENNReal.ofReal (currentAffinity M m b b') := by
      rw [ENNReal.ofReal_mul (by positivity),← mul_assoc,← sum_mul]
      refine mul_le_mul_left ?_ _
      have he : ENNReal.ofReal ((M+1:ℕ) / 4) =
          ∑ _ : Fin (M+1), ENNReal.ofReal (1/4) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [he,mul_sum]
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_left (hw.pair_le hb hb' j) _).trans_eq ?_
      rw [mul_comm (4:ℝ≥0∞),mul_assoc,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num)]
      norm_num [p]
    refine h3.trans ((sum_le_sum fun j _ => row_affinity hm j (p j)
      (hw.paired_rows _ _ j) b b').trans ?_)
    rw [sum_comm]
    refine sum_le_sum fun d _ => (sum_sqrt_mul_le _ _ _).trans ?_
    gcongr
    · exact sum_sectors_le p h1 _
    · exact sum_sectors_le p h2 _

end Choice
end BoseGas2D.Gas
