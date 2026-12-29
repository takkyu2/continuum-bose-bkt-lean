module

public import Gas.Seam
public import Gas.TagMax

/-! # Closed two-step paths of the physical permutation -/

@[expose] public section
noncomputable section
open Equiv Finset

namespace BoseGas2D.Gas.Seam
open Planar

variable {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]

theorem orbit_perm (π : Perm ι) (i j : ι) : π j ∈ orbit π i ↔ j ∈ orbit π i := by
  rw [Tag.mem,Tag.mem,Perm.sameCycle_apply_right]

theorem orbit_sum {B : Type*} [AddCommMonoid B] (π : Perm ι) (i : ι) (F : ι → B) :
    ∑ j ∈ orbit π i, F (π j) = ∑ j ∈ orbit π i, F j := by
  refine Finset.sum_bij (fun j _ => π j) (fun j hj => (orbit_perm _ _ _).mpr hj)
    (fun j _ k _ h => π.injective h) (fun j hj => ?_) (fun _ _ => rfl)
  exact ⟨π.symm j,(orbit_perm _ _ _).mp (by simpa),π.apply_symm_apply _⟩

theorem average_orbit (π : Perm ι) (F : ι → ℝ) :
    ∑ i, (∑ j ∈ orbit π i, F j) / (orbit π i).card = ∑ j, F j := by
  classical
  simp_rw [sum_div,orbit,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h (i : ι) : π.SameCycle i j ↔ π.SameCycle j i := ⟨fun h => h.symm,fun h => h.symm⟩
  simp_rw [h]
  rw [← sum_filter]
  change ∑ i ∈ orbit π j, F j / (orbit π i).card = F j
  rw [sum_congr rfl (fun i hi => by rw [Tag.orbit_eq hi] :
      ∀ i ∈ orbit π j, F j / ((orbit π i).card : ℝ) = F j / (orbit π j).card),
    sum_const,nsmul_eq_mul]
  have hpos : (0:ℝ) < (orbit π j).card := by exact_mod_cast (Tag.size π j).1
  field_simp

def stepCount (π : Perm ι) (A Y : ι → Vertex n) (i : ι) : ℕ :=
  supDist (Y i) (A i) + supDist (A (π i)) (Y i)

def size (π : Perm ι) (A Y : ι → Vertex n) (i : ι) : ℕ :=
  ∑ j ∈ orbit π i, stepCount π A Y j

def pair (d : ℕ) (f : Vertex n) (π : Perm ι) (A Y : ι → Vertex n) (i : ι) : ℝ :=
  jump d f (A i) (Y i) + jump d f (Y i) (A (π i))

def height (d : ℕ) (f : Vertex n) (π : Perm ι) (A Y : ι → Vertex n) (i : ι) : ℝ :=
  ∑ j ∈ orbit π i, pair d f π A Y j

variable (π : Perm ι) (A Y : ι → Vertex n) (i : ι)

theorem distance {j : ι} (hj : j ∈ orbit π i) : supDist (A j) (A i) ≤ size π A Y i := by
  classical
  have hex := ((Tag.mem _ _ _).mp hj).exists_nat_pow_eq
  obtain ⟨k,hk,hmin⟩ : ∃ k : ℕ, (π^k) i = j ∧ ∀ m < k, (π^m) i ≠ j :=
    ⟨Nat.find hex,Nat.find_spec hex,fun _ h => Nat.find_min hex h⟩
  let g (r : ℕ) := (π^r) i
  have had (r a : ℕ) : g (r+a) = (π^r) (g a) := by simp [g,pow_add]
  have hlt (a b : ℕ) (hab : a < b) (hb : b < k) (he : g a = g b) : False := by
    apply hmin (k-b+a) (by omega)
    change g (k-b+a) = j
    rw [had,he,← had,Nat.sub_add_cancel hb.le]
    exact hk
  have hinj : Set.InjOn g (↑(range k) : Set ℕ) := by
    intro a ha b hb he
    exact le_antisymm (le_of_not_gt (fun h => hlt b a h (mem_range.mp ha) he.symm))
      (le_of_not_gt (fun h => hlt a b h (mem_range.mp hb) he))
  have hs : (range k).image g ⊆ orbit π i := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    rw [Tag.mem]
    simp only [g,Perm.sameCycle_pow_right,Perm.SameCycle.rfl]
  unfold size
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  rw [sum_image hinj,← hk]
  change supDist (A (g k)) (A i) ≤ ∑ a ∈ range k, stepCount π A Y (g a)
  clear hs hinj hlt hmin hk
  induction k with
  | zero => simp [g]
  | succ k ih =>
    rw [sum_range_succ,stepCount,show g (k+1) = π (g k) by rw [Nat.add_comm,had,pow_one]]
    have h1 := supDist_triangle (A (π (g k))) (Y (g k)) (A (g k))
    have h2 := supDist_triangle (A (π (g k))) (A (g k)) (A i)
    omega

theorem detour {j : ι} (hj : j ∈ orbit π i) : supDist (Y j) (A i) ≤ 2 * size π A Y i := by
  have h1 := distance π A Y i hj
  have h2 := supDist_triangle (Y j) (A j) (A i)
  have h3 : stepCount π A Y j ≤ size π A Y i :=
    single_le_sum (f := stepCount π A Y) (fun _ _ => Nat.zero_le _) hj
  unfold stepCount at h3
  omega

end BoseGas2D.Gas.Seam
