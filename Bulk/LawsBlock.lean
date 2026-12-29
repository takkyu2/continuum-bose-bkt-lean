module

public import Bulk.LawsOutside

/-! # Orbit masses on the complement of a distinguished cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Flock

variable [Fintype ι] [DecidableEq ι] {i : ι} {C : Finset ι} {π : Perm ι}
    {e : Fin m ↪ ι} {σ : Perm (Fin m)}

lemma outside_orbit (he : Outside C e) (hp : orbit π i = C) (hr : Reads π e σ)
    (j : Fin m) : orbit π (e j) = (orbit σ j).map e := by
  ext k
  rw [BoseGas2D.Gas.Tag.mem,Finset.mem_map]
  constructor
  · intro h
    have hk : k ∉ C := by
      rw [← hp,BoseGas2D.Gas.Tag.mem]
      exact fun h' => he.off j (hp ▸ (BoseGas2D.Gas.Tag.mem _ _ _).mpr (h'.trans h.symm))
    obtain ⟨l,rfl⟩ := (he k).mp hk
    exact ⟨l,(BoseGas2D.Gas.Tag.mem _ _ _).mpr (hr.reflect e.injective h),rfl⟩
  rintro ⟨l,hl,rfl⟩
  exact hr.link ((BoseGas2D.Gas.Tag.mem _ _ _).mp hl)

lemma outside_not (he : Outside C e) (hp : orbit π i = C) (D : Finset (Fin m)) :
    D.map e ≠ C := by
  intro h
  have hi : i ∈ D.map e := by rw [h,← hp,BoseGas2D.Gas.Tag.mem]
  obtain ⟨j,_,he'⟩ := Finset.mem_map.mp hi
  apply he.off j
  rw [he',← h];exact hi

def lift (e : Fin m ↪ ι) : Finset (Fin m) ↪ Finset ι where
  toFun D := D.map e
  inj' := by
    intro X Y he
    change X.map e = Y.map e at he
    ext l
    have h : e l ∈ X.map e ↔ e l ∈ Y.map e := by rw [he]
    simpa using h

lemma outside_cover (he : Outside C e) (hp : orbit π i = C) (hr : Reads π e σ)
    (D : Finset ι) (hd : 0 < mass (orbit π) D) (hn : D ≠ C) :
    ∃ j, (orbit σ j).map e = D := by
  obtain ⟨a,rfl⟩ := mass_pos hd
  have ha : a ∉ C := fun h => hn ((Tag.orbit_eq (π:=π) (i:=i) (hp.symm ▸ h)).trans hp)
  obtain ⟨j,rfl⟩ := (he _).mp ha
  exact ⟨j,(outside_orbit he hp hr _).symm⟩

lemma outside_mass (he : Outside C e) (hp : orbit π i = C) (hr : Reads π e σ)
    (D : Finset (Fin m)) :
    mass (orbit π) (D.map e) = ((m:ℝ) / Fintype.card ι) * mass (orbit σ) D := by
  by_cases hx : ∃ j, orbit σ j = D
  · obtain ⟨j,rfl⟩ := hx
    have hm : 0 < (m:ℝ) := by exact_mod_cast Fin.pos j
    rw [← outside_orbit he hp hr,mass_cycle,mass_cycle,outside_orbit he hp hr,card_map,Fintype.card_fin]
    field_simp
  have hz : mass (orbit σ) D = 0 := le_antisymm (le_of_not_gt (mt mass_pos hx)) (mass_nn _ _)
  rw [hz,mul_zero]
  refine le_antisymm (le_of_not_gt fun h => ?_) (mass_nn _ _)
  obtain ⟨j,hj⟩ := outside_cover he hp hr _ h (outside_not he hp D)
  exact hx ⟨j,(lift e).injective hj⟩

end Bulk.PD
