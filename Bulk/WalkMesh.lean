module

public import Bulk.WalkBand

/-! # Combining the geometric routing bound and the marked costs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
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


lemma initial [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L)
    (F : Loose ha v C R L (Porch.tick T j) r s A H (b/3) q D)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε)
    (hp : 0 ≤ ε) (hp' : (g:ℝ)^6 * (2*ε) ≤ 1/8)
    (hs : Sites L B (s*√(duration (Porch.tick T j) a)) (region g f) O)
    (ht' : u ≤ s*√(duration (Porch.tick T j) a)) (hu : u ≤ B)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hq : fine c q ≤ 1) (hk : V+fine c q ≤ ENNReal.ofReal ε)
    (hf : ∀ I ⊆ region g f, mean hv hL T α (Loss (n:=n) (j:=j)
      (risk L (Porch.tick T j) B r u H b D c k O) I) ≤
        V^I.card * sample hv hL T n j (fun _ _ => 1)) :
    let z := sample hv hL T n j (fun _ _ => 1)
    let x := p*vol g f
    z*wanted g p f ≤ mean hv hL T α (n:=n) (j:=j)
      (fun W π _ => ENNReal.ofReal (Tally.score W π)) + ENNReal.ofReal x*z := by
  intro z x
  let P : Risk n j := risk L (Porch.tick T j) B r u H b D c k O
  let M : Test n j := fun W π _ => ENNReal.ofReal (Tally.score W π)
  let U := costs g p f ε (fine c q) P
  have he : Event P := event _ _ _ _ _ _ _ _ _ _ _
  refine le_trans (b:=mean hv hL T α (fun W π Y => M W π Y + U W π Y)) ?_ ?_
  · have h₁ : z = mean hv hL T α (n:=n) (j:=j) (fun _ _ _ => 1) :=
      (Walk.constant hv hL T ha₀ ha₁ (fun _ _ => 1)).symm
    rw [h₁,mean,mean,sum_mul]
    refine sum_le_sum fun W _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_right (Side.integrated F (Kernel.cutoff hv hL) hh ht hp hs ht' hu hq W) _
  rw [plus hv hL T α (F:=M) (R:=U) (fun _ _ => measurable_const) (he.costs g p f ε (fine c q))]
  exact add_le_add le_rfl (control he (by have := hh.bpos;omega) hp hp' hk hf p)

lemma mesh [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L)
    (F : Loose ha v C R L (Porch.tick T j) r s A H (b/3) q D)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε)
    (hp : 0 ≤ ε) (hp' : (g:ℝ)^6 * (2*ε) ≤ 1/8)
    (hs : Sites L B (s*√(duration (Porch.tick T j) a)) (region g f) O)
    (ht' : u ≤ s*√(duration (Porch.tick T j) a)) (hu : u ≤ B)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hq : fine c q ≤ 1) (hk : V+fine c q ≤ ENNReal.ofReal ε)
    (hf : ∀ I ⊆ region g f, mean hv hL T α (Loss (n:=n) (j:=j)
      (risk L (Porch.tick T j) B r u H b D c k O) I) ≤
        V^I.card * sample hv hL T n j (fun _ _ => 1)) :
    let z := sample hv hL T n j (fun _ _ => 1)
    let x := p*vol g f
    z*wanted g p f ≤ (ENNReal.ofReal x*z +
      ENNReal.ofReal n*sample hv hL T n j (fun π _ => giant x π)) + ENNReal.ofReal x*z := by
  intro z x
  let M : Test n j := fun W π _ => ENNReal.ofReal (Tally.score W π)
  refine (initial hv hL F hh ht hp hp' hs ht' hu ha₀ ha₁ hq hk hf).trans ?_
  exact add_le_add ((Walk.mono hv hL T α (F:=M) (R:=fun _ π _ => ENNReal.ofReal (longest π))
    (fun W _ _ => ENNReal.ofReal_le_ofReal (min_le_right ..))).trans (longest_le hv hL T x (by unfold x vol;positivity) n j ha₀ ha₁))
    le_rfl

end Bulk.Walk
