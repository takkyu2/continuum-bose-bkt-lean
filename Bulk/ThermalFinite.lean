module

public import Bulk.ThermalMass
public import Bulk.AxesBound

/-! # Scaling uniform normal-phase estimates back to physical variables -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {r : ℝ}

theorem finite (hr : 0 < r) (h : r < critical) :
    ∃ δ C c B b : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < b ∧
      ∀ v : Space → ℝ≥0∞, IsRepulsive v → ∀ (n : ℕ) (L T : ℝ), 0 < L → 0 < T →
      1 ≤ Real.sqrt T * L → size n L / thermal T ≤ r → size n L * strength v ^ 3 ≤ δ →
      (∀ e, superfluidFraction (Axes.moved e v) L T (n+1) ≤
        C * (size n L / thermal T) * Real.exp (-c * (Real.sqrt T * L))) ∧
      (∀ x z, (densityMatrix v L T n x (x+z)).re ≤ C * size n L *
        Real.exp (-c * Real.sqrt T * torusNorm L z)) ∧
      tagMean v L T n (fun k => Real.exp (b*k)) ≤ B := by
  obtain ⟨δ,C,c,B,b,hδ,hC,hc,hB,hb,hh⟩ := estimates hr h
  refine ⟨δ,C,c,B,b,hδ,hC,hc,hB,hb,fun v hv n L T hL hT hbox hn hvn => ?_⟩
  let a := Real.sqrt T
  have ha : 0 < a := by unfold a;positivity
  have ha' : T/a^2 = 1 := by rw [show a^2 = T from Real.sq_sqrt hT.le,div_self hT.ne']
  have hsize : size n (a*L) = size n L / thermal T := by rw [scaled_size ha hL,thermal_eq hT]
  have hn' := hsize.trans_le hn
  have hu := scaled_legal hv ha
  have hr' := scaled_law ha v
  obtain ⟨_,hm,ht⟩ := hh _ hu n _ hbox hn' ((gas hv ha hL n).trans_le hvn)
  refine ⟨fun e => ?_,fun x z => ?_,?_⟩
  · have hve := Axes.legal e hv
    have hn'' := hh _ (scaled_legal hve ha) n _ hbox hn' (by
      rw [gas hve ha hL,Axes.mass e hv];exact hvn)
    rw [← Dilate.fraction ha hve (scaled_legal hve ha) (scaled_law ha _) hL hT,ha',← hsize]
    exact hn''.1
  · have hm' := hm (a • x) (a • z)
    rw [← smul_add, ← ha',Dilate.density ha hv hu hr' hL hT,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      distance ha,scaled_size ha hL,← mul_assoc (-c) a] at hm'
    field_simp at hm'
    simpa only [mul_comm a c,neg_mul] using hm'
  · unfold tagMean at ht ⊢
    rw [← Dilate.average ha hv hu hr' hL hT,ha']
    exact ht

end Bulk.Normal
