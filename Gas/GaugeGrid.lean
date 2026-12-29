module

public import Gas.GaugePair

/-! # Uniformity in both endpoints on a fixed torus -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

open GridLower

variable {L T Ct La θ ρ D S u K : ℝ} {k m n : ℕ}

theorem all_pairs [NeZero k] (hL : 0 < L) (hT : 0 < T)
    (hu : 0 ≤ u) (hs : L/k ≤ S) (hs1 : 1 ≤ (L/k)^2)
    (hρ : 0 < ρ) (hD : 0 < D) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hCt : 0 < Ct) (hG : θ * (Ct * (ρ / T)) ≤ 1)
    (htilt : Disk.TiltControl ρ T u 30 Ct K La) (hla : La ≤ L)
    (hl : K ≤ (L/k)^2*u) (hr : (L/k)^2*u ≤ 4 * K)
    (hm : 1 ≤ m) (hn : ((n+1:ℕ):ℝ) ≤ 4 * ρ * L^2)
    (hμ : ∀ᶠ p : ℕ in atTop, ∀ a, gridMean (disk ρ) L T m (fun w : Legs (n+1) (2^(p+1)-1) =>
      ENNReal.ofReal ((boxCount L k {a} (fun i => w i 0) : ℝ)^2)) ≤ ENNReal.ofReal (D*ρ^2)) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ x z : Plane, gridOpen (disk ρ) L T m (2^p-1) n x (x+z) ≤
      ENNReal.ofReal (((16*D+32) * Real.exp 2 * (1+2*S)) * ρ * (1+torusNorm L z)^(-(θ/120))) *
        gridPart (disk ρ) L T m (2^p-1) (n+1) := by
  have hv := Disk.repulsive hρ
  have hall : ∀ᶠ p : ℕ in atTop, ∀ (c d : Fin 2 → ZMod k) (z : Plane) (R : Set Plane),
      MeasurableSet R → 1 ≤ 4*volume R →
      (∀ x ∈ R, x ∈ cell L ∧ boxOf L k x = c ∧ boxOf L k (x+z) = d) →
      gridOpen (disk ρ) L T m (2^(p+1)-1) n 0 z ≤
      ENNReal.ofReal (((16*D+32) * Real.exp 2 * (1+2*S)) * ρ * (1+torusNorm L z)^(-(θ/120))) *
        gridPart (disk ρ) L T m (2^(p+1)-1) (n+1) := by
    refine eventually_all.2 fun c => eventually_all.2 fun d => ?_
    obtain ⟨f,F,hf,hp,hF,_,hc,hd,hW⟩ :=
      htilt L k c d (1/30) hla (NeZero.pos k) hl hr (by norm_num) le_rfl
    exact pair hv hL hT hu hs hρ hD hθ hθ1 (by positivity) hG c d hf hp hF hc hd
      (hW m (n+1) hm hn) hμ
  obtain ⟨p₀,hp⟩ := eventually_atTop.1 hall
  refine ⟨p₀+1,fun p hge x z => ?_⟩
  obtain _|p := p
  · omega
  rw [gridOpen_translate hv hL hT]
  have hk := NeZero.pos k
  let s := L/k
  have hs0 : 0 < s := by unfold s; positivity
  have hsL : k * s = L := by unfold s; field_simp
  refine hp p (by omega) (vertexBox (0 : Planar.Vertex k)) (vertexBox (farVertex k s z)) z
    (twoCells k s z) (measurableSet_twoCells z) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_right (le_volume_twoCells hs0 z) 4)
    rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by change 1 ≤ 4 * ((L/k)^2 / 4); linarith)
  intro a ha
  simpa only [twoCells,mem_setOf_eq,hsL] using ha

end BoseGas2D.Gas.Gauge
