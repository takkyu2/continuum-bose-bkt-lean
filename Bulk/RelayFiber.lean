module

public import Bulk.RelayBridge

/-! # Common mass from two square-integrable densities, and back -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


variable {X D : Type*} [Fintype X] [Nonempty X] [DecidableEq D]
variable {P Q : X → D} {s : Finset D}

def slice (P : X → D) (w : X → ℝ) (d : D) := av (fun x => if P x = d then w x else 0)

def law (P : X → D) := slice P (fun _ => 1)

theorem law_nonneg (P : X → D) (d : D) : 0 ≤ law P d :=
  av_nonneg fun _ => by split <;> norm_num

theorem law_zero (P : X → D) (d : D) (h : d ∉ univ.image P) : law P d = 0 := by
  have hn (x : X) : P x ≠ d := fun he => h (mem_image.mpr ⟨x,mem_univ _,he⟩)
  simp [law,slice,hn]

theorem av_eq {P : X → D} (hs : ∀ x, P x ∈ s) (w : X → ℝ) (g : D → ℝ) :
    av (fun x => w x * g (P x)) = ∑ d ∈ s, slice P w d * g d := by
  simp only [slice, ← av_mul, ← av_sum]
  refine av_congr fun x => ?_
  rw [sum_eq_single_of_mem (P x) (hs x)]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]

theorem sum_slice (hs : ∀ x, P x ∈ s) (w : X → ℝ) :
    ∑ d ∈ s, slice P w d = av w := by
  simpa only [mul_one] using (av_eq hs w (fun _ => 1)).symm

theorem law_total (hs : ∀ x, P x ∈ s) : ∑ d ∈ s, law P d = 1 :=
  (sum_slice hs _).trans (av_const _)

theorem av_law (hs : ∀ x, P x ∈ s) (g : D → ℝ) :
    av (fun x => g (P x)) = ∑ d ∈ s, law P d * g d := by
  simpa only [one_mul, law] using av_eq hs (fun _ => 1) g

def affinity (s : Finset D) (P Q : X → D) := ∑ d ∈ s, √(law P d * law Q d)

structure Match (P Q : X → D) (K : ℝ) (w : Pair X) : Prop where
  pos : ∀ b x, 0 ≤ w b x
  mass : ∀ b, av (w b) = 1
  cost : ∀ b, cross w w b ≤ K
  move : ∀ g : D → ℝ,
    av (fun x => w false x * g (P x)) = av (fun x => w true x * g (Q x))

def tilt (P Q : X → D) (a : ℝ) (d : D) := √(law P d * law Q d) / law P d / a

theorem tilt_weight (P Q : X → D) (a : ℝ) (d : D) :
    law P d * tilt P Q a d = √(law P d * law Q d) / a := by
  unfold tilt
  by_cases h : law P d = 0
  · simp [h]
  · field_simp

theorem tilt_energy (P Q : X → D) (a : ℝ) (d : D) :
    law P d * (tilt P Q a d * tilt P Q a d) ≤ law Q d / a ^ 2 := by
  have hn := law_nonneg Q d
  unfold tilt
  by_cases h : law P d = 0
  · rw [h,zero_mul]
    positivity
  · rw [← sq,div_pow,div_pow,Real.sq_sqrt (mul_nonneg (law_nonneg _ _) hn)]
    exact le_of_eq (by field_simp)

theorem tilt_cost (hp : ∀ x, P x ∈ s) (hq : ∀ x, Q x ∈ s) (a : ℝ) :
    av (fun x => tilt P Q a (P x) * tilt P Q a (P x)) ≤ 1 / a^2 := by
  rw [av_law hp (fun d => tilt P Q a d * tilt P Q a d)]
  refine le_trans (sum_le_sum fun d _ => tilt_energy P Q a d) ?_
  rw [← sum_div,law_total hq]

theorem tilt_mass (hp : ∀ x, P x ∈ s) {a : ℝ} (ha : 0 < a)
    (he : affinity s P Q = a) :
    av (fun x => tilt P Q a (P x)) = 1 := by
  rw [av_law hp (tilt P Q a)]
  simp_rw [tilt_weight]
  rw [← sum_div, ← affinity, he, div_self ha.ne']

theorem match_of_affinity (hp : ∀ x, P x ∈ s) (hq : ∀ x, Q x ∈ s) {a : ℝ}
    (ha : 0 < a) (he : a ≤ affinity s P Q) :
    ∃ w, Match P Q (1/a^2) w := by
  let h := affinity s P Q
  have hh : 0 < h := ha.trans_le he
  have he' : affinity s Q P = h := sum_congr rfl fun d _ => by rw [mul_comm]
  have hle : 1 / h^2 ≤ 1 / a^2 := by gcongr
  let w : Pair X := fun b x => if b then tilt Q P h (Q x) else tilt P Q h (P x)
  refine ⟨w,?_,?_,?_,?_⟩
  · intro b x
    have h1 := law_nonneg P (P x)
    have h2 := law_nonneg Q (Q x)
    cases b <;> simp only [w,Bool.false_eq_true,ite_false,ite_true,tilt] <;> positivity
  · intro b
    cases b
    · exact tilt_mass hp hh rfl
    · exact tilt_mass hq hh he'
  · intro b
    cases b
    · exact (tilt_cost hp hq h).trans hle
    · exact (tilt_cost hq hp h).trans hle
  · intro g
    change av (fun x => tilt P Q h (P x) * g (P x)) = av (fun x => tilt Q P h (Q x) * g (Q x))
    rw [av_law hp (fun d => tilt P Q h d * g d),av_law hq (fun d => tilt Q P h d * g d)]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, ← mul_assoc, tilt_weight, tilt_weight, mul_comm (law P d)]

theorem slice_le (P : X → D) (w : X → ℝ) (d : D) {K : ℝ} (hK : 0 < K) :
    slice P w d ≤ K * law P d + slice P (fun x => w x * w x) d / (4*K) := by
  rw [div_eq_mul_inv, law, slice, slice, slice, ← mul_av, ← av_mul, ← av_add]
  apply av_mono
  intro x
  by_cases h : P x = d
  · simp only [h,ite_true]
    field_simp
    nlinarith [sq_nonneg (2*K - w x)]
  · simp [h]

theorem Match.le_affinity {K : ℝ} {w : Pair X} (m : Match P Q K w)
    (hp : ∀ x, P x ∈ s) (hq : ∀ x, Q x ∈ s) (hK : 0 < K) :
    1 / (2*K) ≤ affinity s P Q := by
  have h (d : D) : slice P (w false) d = slice Q (w true) d := by
    simpa only [slice,mul_ite,mul_one,mul_zero] using m.move (fun y => if y = d then 1 else 0)
  have hi (d : D) :
      slice P (w false) d ≤ K * √(law P d * law Q d) +
        slice P (fun x => w false x * w false x) d / (4*K) +
        slice Q (fun x => w true x * w true x) d / (4*K) := by
    have h₁ : 0 ≤ slice P (fun x => w false x * w false x) d :=
      av_nonneg fun x => by split; exact mul_self_nonneg _; exact le_rfl
    have h₂ : 0 ≤ slice Q (fun x => w true x * w true x) d :=
      av_nonneg fun x => by split; exact mul_self_nonneg _; exact le_rfl
    have h₃ := law_nonneg P d
    have h₄ := law_nonneg Q d
    rcases le_total (law P d) (law Q d) with hle | hle
    · have hz : law P d ≤ √(law P d * law Q d) :=
        (Real.le_sqrt h₃ (by positivity)).mpr (by rw [sq]; gcongr)
      exact (slice_le P _ d hK).trans ((add_le_add_left
        (mul_le_mul_of_nonneg_left hz hK.le) _).trans (le_add_of_nonneg_right (by positivity)))
    · have hz : law Q d ≤ √(law P d * law Q d) :=
        (Real.le_sqrt h₄ (by positivity)).mpr (by rw [sq]; gcongr)
      rw [h d]
      exact (slice_le Q _ d hK).trans (add_le_add_left
        ((mul_le_mul_of_nonneg_left hz hK.le).trans (le_add_of_nonneg_right (by positivity))) _)
  have hsum := sum_le_sum (s := s) fun d _ => hi d
  rw [sum_slice hp,m.mass,sum_add_distrib,sum_add_distrib,← mul_sum,← affinity,
    ← sum_div,← sum_div,sum_slice hp,sum_slice hq] at hsum
  have h1 := m.cost false
  have h2 := m.cost true
  unfold cross at h1 h2
  field_simp at hsum ⊢
  simp only [sq] at hsum
  by_contra! hbad
  linarith only [h1,h2,hsum,mul_lt_mul_of_pos_left hbad hK]

end Bulk.Relay
