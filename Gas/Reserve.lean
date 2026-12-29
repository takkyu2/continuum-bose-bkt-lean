module

public import Gas.Stock

/-! # Keeping one coin in reserve on every edge -/

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal

namespace BoseGas2D.Gas.Choice
open Planar

variable {N M : ℕ} [NeZero N]

/-- Put one row aside. All other rows are retained in their original order. -/
def rows (N : ℕ) (j : Fin (M+1)) : (Edge N → Bool) × Coins N M ≃ Coins N (M+1) where
  toFun a e := j.insertNth (a.1 e) (a.2 e)
  invFun c := (fun e => c e j, fun e k => c e (j.succAbove k))
  left_inv a := by ext <;> simp
  right_inv c := by
    funext e k
    refine j.succAboveCases ?_ (fun l => ?_) k <;> simp

def rowCurrent (m : Mask N) (a : Edge N → Bool) (e : Edge N) : ℤ :=
  if m e then 0 else if a e then 1 else 0

omit [NeZero N] in
lemma current_rows (m : Mask N) (j : Fin (M+1)) (a : Edge N → Bool) (c : Coins N M) :
    current m (rows N j (a,c)) = rowCurrent m a + current m c := by
  funext e
  simp only [rows,Equiv.coe_fn_mk,current,rowCurrent,Pi.add_apply]
  cases m e
  · rw [Fin.sum_univ_succAbove _ j]; simp
  · simp

theorem sector_rows (m : Mask N) (j : Fin (M+1)) (w : Coins N (M+1) → ℝ≥0∞) (d : Vertex N → ℤ) :
    sector m w d = ∑ a : Edge N → Bool,
      sector m (fun c => w (rows N j (a,c))) (d - divergence (rowCurrent m a)) := by
  unfold sector
  rw [← Equiv.sum_comp (rows N j), Fintype.sum_prod_type]
  simp only [current_rows, divergence_add, eq_sub_iff_add_eq', eq_comm]

open Classical in
theorem row_affinity {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    (j : Fin (M+1)) (w : Coins N (M+1) → ℝ≥0∞)
    (hw : ∀ a : Edge N → Bool, IsLocal m fun c => w (rows N j (a,c))) (b b' : Vertex N) :
    (∑ c, w c) * ENNReal.ofReal (currentAffinity M m b b') ≤
      ∑ d ∈ univ.image fun l : Coins N (M+1) => divergence (current m₀ l),
        (sector m₀ w d * sector m₀ w (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ) := by
  let I := univ.image fun l : Coins N (M+1) => divergence (current m₀ l)
  let J := univ.image fun l : Coins N M => divergence (current m₀ l)
  let f (a : Edge N → Bool) (d : Vertex N → ℤ) :=
    sector m₀ (fun c => w (rows N j (a,c))) (d - divergence (rowCurrent m₀ a))
  have hsec (d : Vertex N → ℤ) : sector m₀ w d = ∑ a, f a d := sector_rows m₀ j w d
  refine le_trans ?_ (sum_le_sum fun d _ =>
    show (∑ a, (f a d * f a (d + Pi.single b 1 - Pi.single b' 1)) ^ (1/2:ℝ)) ≤ _ by
      rw [hsec,hsec]
      exact sum_sqrt_mul_le _ _ _)
  rw [sum_comm,← Equiv.sum_comp (rows N j) w,Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun a _ => ?_
  let D := divergence (rowCurrent m₀ a)
  have hsub : J.image (D + ·) ⊆ I := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨c,_,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨rows N j (a,c),mem_univ _,by rw [current_rows,divergence_add]⟩
  refine ((hw a).affinity_le hm b b').trans (le_trans ?_ (sum_le_sum_of_subset hsub))
  rw [sum_image (fun _ _ _ _ h => add_left_cancel h)]
  refine sum_le_sum fun d _ => ?_
  dsimp only [f,D]
  have h (x : Vertex N → ℤ) : x + d + Pi.single b 1 - Pi.single b' 1 - x =
      d + Pi.single b 1 - Pi.single b' 1 := by abel
  rw [h,add_sub_cancel_left]

def pin (e : Edge N) (j : Fin M) (w : Coins N M → ℝ≥0∞) (c : Coins N M) :=
  if c e j = false then w c else 0

def flip (e : Edge N) (j : Fin M) (c : Coins N M) : Coins N M :=
  Function.update c e (Function.update (c e) j (!(c e j)))

omit [NeZero N] in
lemma flip_flip (e : Edge N) (j : Fin M) : Function.Involutive (flip e j) := by
  intro c
  funext a i
  by_cases ha : a = e
  · subst a
    by_cases hi : i = j <;> simp [flip,hi]
  simp [flip,ha]

theorem sum_pin (e : Edge N) (j : Fin M) (w : Coins N M → ℝ≥0∞)
    (hw : ∀ c, w (flip e j c) = w c) :
    ∑ c, w c = 2 * ∑ c, pin e j w c := by
  let E := (flip_flip e j).toPerm
  rw [two_mul]
  have hsum := Equiv.sum_comp E (pin e j w)
  calc _ = (∑ c, pin e j w (E c)) + ∑ c, pin e j w c := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        change w c = pin e j w (flip e j c) + _
        have hs : flip e j c e j = !(c e j) := by simp [flip]
        simp only [pin, hw, hs]
        cases c e j <;> simp
    _ = _ := by rw [hsum]

omit [NeZero N] in
theorem IsLocal.flip {m : Mask N} {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w)
    {e : Edge N} (he : m e = false) (j : Fin M) (c : Coins N M) :
    w (Choice.flip e j c) = w c := by
  refine hw _ _ fun a ha => ?_
  have hne : a ≠ e := by rintro rfl; simp [he] at ha
  simp [Choice.flip,hne]

def paired (e e' : Edge N) (j : Fin M) (w : Coins N M → ℝ≥0∞) : Coins N M → ℝ≥0∞ :=
  pin e' j (pin e j w)

theorem IsLocal.pair_le {m : Mask N} {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w)
    {e e' : Edge N} (he : m e = false) (he' : m e' = false) (j : Fin M) :
    ∑ c, w c ≤ 4 * ∑ c, paired e e' j w c := by
  rw [sum_pin e j w (hw.flip he j),show (4:ℝ≥0∞)=2*2 by norm_num,mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h : e = e'
  · subst e'
    have hp : paired e e j w = pin e j w := by
      funext c
      unfold paired pin
      split_ifs <;> rfl
    rw [hp,two_mul]
    exact le_add_right le_rfl
  apply le_of_eq
  refine sum_pin e' j (pin e j w) (fun c => ?_)
  rw [pin,pin,hw.flip he']
  simp [Choice.flip,h]

theorem IsLocal.paired_rows {m : Mask N} {w : Coins N (M+1) → ℝ≥0∞} (hw : IsLocal m w)
    (e e' : Edge N) (j : Fin (M+1)) (a : Edge N → Bool) :
    IsLocal m (fun c => paired e e' j w (rows N j (a,c))) := by
  intro c c' h
  have hc : w (rows N j (a,c)) = w (rows N j (a,c')) :=
    hw _ _ (fun d hd => by simp only [rows,Equiv.coe_fn_mk,h d hd])
  simp only [paired,pin,hc]
  simp [rows]

end BoseGas2D.Gas.Choice
