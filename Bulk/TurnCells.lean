module

public import Bulk.RouteEstimate
public import Bulk.SurviveDefs

/-! # An embedded integer cube of source cells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route
open scoped ENNReal
open Bulk.Cubic (Vertex)



def embed (N : ℕ) (z : Point) : Vertex N := (z.1,z.2.1,z.2.2)

def loc (z : Point) : Fin 3 → ℤ := ![z.1,z.2.1,z.2.2]

def home (s : ℝ) (x : Space) : Point :=
  ((squareOf s x 0).toNat,(squareOf s x 1).toNat,(squareOf s x 2).toNat)

variable {N b j : ℕ} {s : ℝ} {x : Space} {z : Point}

lemma embed_bounds (h : b^j ≤ N) (hz : z ∈ region b j) :
    z.1 < N ∧ z.2.1 < N ∧ z.2.2 < N := by
  have hh := descend_bound hz
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,mul_one] at hh
  omega

def unpack (N : ℕ) [NeZero N] (v : Vertex N) : Point :=
  (v.1.val,v.2.1.val,v.2.2.val)

lemma unpack_embed [NeZero N] (h : b^j ≤ N) (hz : z ∈ region b j) :
    unpack N (embed N z) = z := by
  obtain ⟨h1,h2,h3⟩ := embed_bounds h hz
  simp only [unpack,embed,ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2,
    ZMod.val_natCast_of_lt h3]

lemma embed_inj [NeZero N] (h : b^j ≤ N) :
    Set.InjOn (embed N) ↑(region b j) := by
  intro v hv w hw he
  have ht := congrArg (unpack N) he
  rwa [unpack_embed h hv,unpack_embed h hw] at ht

lemma sq_bounds (hs : 0 < s) (hx : x ∈ cell (N*s)) (i : Fin 3) :
    0 ≤ squareOf s x i ∧ (squareOf s x i).toNat < N := by
  have h1 := Int.floor_nonneg.mpr (div_nonneg (hx i).1 hs.le)
  have h2 : ⌊x i / s⌋ < (N:ℤ) :=
    Int.floor_lt.mpr (by push_cast; exact (div_lt_iff₀ hs).mpr (hx i).2)
  unfold squareOf
  omega

lemma home_sq (hs : 0 < s) (hx : x ∈ cell (N*s)) : loc (home s x) = squareOf s x := by
  ext i
  fin_cases i <;> simp [home,loc,Int.toNat_of_nonneg (sq_bounds hs hx _).1]

lemma home_is [NeZero N] (hs : 0 < s) (hx : x ∈ cell (N*s)) (h : b^j ≤ N)
    (hz : z ∈ region b j) (he : (fun i => (squareOf s x i : ZMod N)) = vertexBox (embed N z)) :
    home s x = z := by
  have hr (i : Fin 3) : ((vertexBox (embed N z) i).val) = (squareOf s x i).toNat := by
    rw [← he]
    have hh := sq_bounds hs hx i
    change ((squareOf s x i : ZMod N)).val = _
    rw [← ZMod.val_natCast_of_lt hh.2,← Int.cast_natCast,Int.toNat_of_nonneg hh.1]
  rw [← unpack_embed h hz]
  exact Prod.ext (hr 0).symm (Prod.ext (hr 1).symm (hr 2).symm)

end Bulk.Turn
