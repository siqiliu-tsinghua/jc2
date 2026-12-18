module

public import J2.Seven360.Fourth.Poles
public import J2.Residue.TiltedMoment
public import J2.Residue.Partner
public import J2.Residue.LevelZero

/-! # A regular exterior or two opposite tangent centres -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


structure StartsHere (P Q : Plane K) : Prop where
  early : ∀ {i : ℕ} {a : K}, i < 25 → AtIndex P Q 48 400 i a → a = 0
  live : AtIndex P Q 48 400 25 0 → ∀ {a : K}, AtIndex P (y K*Q) 48 400 26 a → a ≠ 0

structure Turn (P Q : Plane K) (z u v : K) : Prop where
  table : ∃ T, Table P Q T 48 216 2
  sep : z ≠ -z
  pair : border (invert 2 48 P) = (X-C z)^24*(X-C (-z))^24
  left : Tangent (invert 2 48 P) z u
  right : Tangent (invert 2 48 P) (-z) v
  src : Source (invert 2 48 P) (invert 2 216 Q) 48 360 (-2)

omit [CharZero K] [IsAlgClosed K] in
theorem frac (h : Table P Q R 48 n k) : Fraction P Q 48 1 R := by
  obtain ⟨L,_,he⟩ := h.div
  exact ⟨h.low,L,by rw [map_one,one_mul,he]⟩

theorem Ridge.vanish {a b : ℤ} (r : Ridge P a b) (h : Table P Q R 48 n k)
    (t : StartsHere P Q) (hs : Source P Q 48 72 4) :
    slice R 47 = 0 := by
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i 25 with hi|hi
  · exact t.early hi ⟨_,_,h.forward 400,(slice_coeff ..).symm⟩
  exact r.kill (frac h) h.monic hs hi

omit [CharZero K] [IsAlgClosed K] in
theorem curve (h : Table P Q R 48 n k) (hk : 0 < k) :
    ∃ W, Table P (y K*Q) W 48 (1+n) k := by
  apply table h.monic (by decide) hk h.first
  rw [Nat.cast_add,add_mul,Nat.cast_one,one_mul]
  exact (bound_y _ _).mul h.second

omit [IsAlgClosed K] in
theorem depressed (h : MonicY P 48) (he : Bound (dir 1 2) P 96)
    (hd : (slice P 47).natDegree ≤ 1)
    (hv : border (invert 2 48 P) = (X-C v)^24*(X-C w)^24) : w = -v := by
  have hp : MonicY (invert 2 48 P) 48 := h.invert he
  have hn : (border (invert 2 48 P)).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by rw [hp.border_degree]; decide),hp.border_degree,
      show 48-1 = 47 from rfl,border_coeff]
    change entry (reindex (dir 1 2) 96 1 P) 0 47 = 0
    rw [he.reindex_entry (i := 2) (by decide),← slice_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hv,((monic_X_sub_C v).pow 24).nextCoeff_mul ((monic_X_sub_C w).pow 24),
    (monic_X_sub_C v).nextCoeff_pow,(monic_X_sub_C w).nextCoeff_pow,
    nextCoeff_X_sub_C,nextCoeff_X_sub_C,nsmul_eq_mul,nsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -hn/24

theorem turn (t : Exterior P Q) (hd : (slice P 47).natDegree ≤ 1) (s : StartsHere P Q)
    (hp : ¬Bound (dir 1 1) P 48) : ∃ z u v, Turn P Q z u v := by
  obtain ⟨f,J,h⟩ := t.pair
  obtain ⟨a,b,r⟩ := ridge t.monic hd hp
  obtain ⟨T,ht⟩ := table t.monic (by decide) (by decide : 0 < 6) t.first (n := 72) t.second
  have h₀ := r.vanish ht s h.source
  have hl {x : K} (hh : AtIndex P (y K*Q) 48 400 26 x) := s.live ⟨P,T,ht.forward 400,by rw [show 48-1 = 47 from rfl,← slice_coeff,h₀,coeff_zero]⟩ hh
  have hb : Below P Q 48 1 :=
    Below.start.succ (by rw [pow_zero,one_mul];exact ⟨1,T,one_ne_zero,frac ht,h₀⟩)
  obtain ⟨W,hw⟩ := curve ht (by decide)
  obtain ⟨hs,z,_,hz⟩ := r.slope (by simpa using frac hw)
    hb t.monic (hl ⟨P,W,hw.forward 400,(slice_coeff ..).symm⟩) h
  obtain ⟨h₁,h₂⟩ := r.level hs
  have hv : Bound (dir 1 2) Q 432 := by
    intro d hd'
    have := t.second _ hd'
    rw [wt_dir] at this ⊢;omega
  obtain ⟨B,g⟩ := table t.monic (by decide) (by decide : 0 < 2) h₁ (n := 216) hv
  obtain ⟨D,hD⟩ := curve g (by decide)
  have hs' : Source (invert 2 48 P) (invert 2 216 Q) 48 360 (-2) :=
    g.source h.source (by decide) (by decide) (by decide)
  have hg := hD.reverse 700
  rw [show invert 2 (1+216) (y K*Q) = y K*invert 2 216 Q by
    simpa only [pow_one] using g.invert_moment 1] at hg
  obtain ⟨u,v,l,w,hu,hv,hu',hv'⟩ := poles (t.monic.invert h₁) hs' (h₂.symm ▸ hz)
    (g.reverse 700) hg
    (by rw [g.reverse_entry (i := 24) (by decide),← slice_coeff,r.vanish g s h.source,coeff_zero])
    (by rw [hD.reverse_entry (i := 26) (by decide)];exact hl ⟨P,D,hD.forward 400,rfl⟩)
  have hh := depressed t.monic h₁ hd hv
  rw [hh] at hu hv hv'
  exact ⟨u,l,w,⟨B,g⟩,hu,hv,hu',hv',hs'⟩

end Fourth

end J2.Seven360
