module

public import Gas.FullWeight
public import Gas.Renewal
public import BoseGas2D.Gas.HighTemperature

/-! # The canonical ratio with the full weight of each returning cycle -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace BoseGas2D.Gas.Disk
open LoopBounds

def perParticle (ρ T R : ℝ) (k : ℕ) := cycleBase ρ T R k / (R*ρ)

theorem grid_per_particle {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (m j n k : ℕ) (hk : 1 ≤ k) (hn : ((n + k : ℕ) : ℝ) ≤ R * ρ * L ^ 2) :
    ENNReal.ofReal (R * ρ * L ^ 2) *
        (ENNReal.ofReal (perParticle ρ T R k) * torusPart (disk ρ) L T m j n) ≤
      cycleTerm (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1 : ℝ))))
        (legEnergy (disk ρ) L (1 / T / (j + 1 : ℝ)) m) n k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ R * ρ * L ^ 2 := (Nat.cast_le.mpr (Nat.le_add_right n k)).trans hn
  refine le_trans ?_ (grid_cycle_base hρ hL hT m j n k hk hn')
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact le_of_eq (by unfold perParticle; field_simp)

theorem grid_price {ρ L T R : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (m j n B : ℕ) (hB : B ≤ n)
    (hn : (n : ℝ) ≤ R * ρ * L ^ 2) :
    ∑ k ∈ Finset.Icc 1 B, ENNReal.ofReal (perParticle ρ T R k) *
      torusPart (disk ρ) L T m j (n - k) ≤ torusPart (disk ρ) L T m j n := by
  let h := 1 / T / (j + 1 : ℝ)
  let M := legKernel (periodicHeat L h) (j := j)
  let E := legEnergy (disk ρ) L h m (j := j)
  let P := fun n => torusPart (disk ρ) L T m j n
  have hM : Measurable (Function.uncurry M) :=
    measurable_legKernel (measurable_periodicHeat L (by unfold h; positivity)) j
  have hE : Measurable (Function.uncurry E) := measurable_legEnergy (measurable_disk ρ) L h m j
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < R * ρ * L ^ 2)).ne' ENNReal.ofReal_ne_top).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 B, cycleTerm (cellLegs L j) M E (n - k) k := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
      exact grid_per_particle hρ hL hT hR m j _ _ hk1 (by rw [Nat.sub_add_cancel (hkB.trans hB)]; exact hn)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, cycleTerm (cellLegs L j) M E (n - k) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hB)
        fun _ _ _ => zero_le
    _ = (n : ℝ≥0∞) * P n := sum_cycleTerm hM hE n
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hn) _

theorem full_ratio {ρ T S : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hS : T ≤ S)
    (h : 4*Real.pi*ρ/T < Real.log (T/Real.pi) - T/(Real.pi^2*ρ)) :
    ∃ R D c : ℝ, 1 < R ∧ 0 < D ∧ 0 < c ∧
      ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 2 → ∀ i ≤ N,
        torusPart (disk ρ) L S m j (N-i) ≤ ENNReal.ofReal (D * Real.exp (-c * i)) *
          torusPart (disk ρ) L S m j N := by
  obtain ⟨B,hB⟩ := strict_base hρ hT h
  obtain ⟨c,hc,hp⟩ := strict_near hB
  let R := 1+c
  have hR : 1 < R := lt_add_of_pos_right _ hc
  have hR0 := one_pos.trans hR
  have hs := hT.trans_le hS
  have hq := cost_pos hρ hs hR0
  have hw : 1 ≤ ∑ k ∈ Finset.Icc 1 B, perParticle ρ S R k * Real.exp (-c*k) := by
    apply le_of_mul_le_mul_left _ (mul_pos hR0 hρ)
    rw [mul_one,Finset.mul_sum]
    refine hp.le.trans (Finset.sum_le_sum fun k hk => ?_)
    rw [perParticle,← mul_assoc,mul_div_cancel₀ _ (mul_pos hR0 hρ).ne']
    exact mul_le_mul_of_nonneg_right (base_increase hρ hT hS hR0 (Finset.mem_Icc.mp hk).1)
      (Real.exp_pos _).le
  refine ⟨R, headCost (insertionCost ρ S R) c B,c,hR,headCost_pos _ _ _,hc,
    fun L hL m j N hN i hi => ?_⟩
  have hL0 := one_pos.trans_le hL
  have hn (n : ℕ) (hn : n ≤ N) : (n : ℝ) ≤ R * ρ * L ^ 2 := (Nat.cast_le.mpr hn).trans hN
  exact renewal_ratio (P := torusPart (disk ρ) L S m j) hq
    (fun k hk => (div_pos (cycleBase_pos hs (Finset.mem_Icc.mp hk).1) (mul_pos hR0 hρ)).le) hw
    (fun n hn' hb => grid_price hρ hL0 hs hR0 m j n B hb (hn _ hn'))
    (fun n hn' => ratio_many hρ hL0 hs hR0 m j n (hn _ hn')) i N le_rfl hi

theorem full_normal {ρ T S : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hS : T ≤ S)
    (h : 4*Real.pi*ρ/T < Real.log (T/Real.pi) - T/(Real.pi^2*ρ)) :
    IsNormalPhase (disk ρ) ρ S := by
  obtain ⟨R,D,b,hR,hD,hb,hr⟩ := full_ratio hρ hT hS h
  obtain ⟨C,c,hC,hc,hh⟩ := high_of_ratio hρ (hT.trans_le hS) hD hb hr
  refine ⟨C, c, (R - 1) * ρ, 1, hC, hc, mul_pos (by linarith) hρ, one_pos, fun n L hL hn =>
    hh n L hL ?_⟩
  have : 0 < L := one_pos.trans_le hL
  exact (div_le_iff₀ (by positivity : 0 < L ^ 2)).mp (by linarith [(abs_le.mp hn).2])

end BoseGas2D.Gas.Disk
