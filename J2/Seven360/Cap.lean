module

public import J2.Seven360.Pattern

/-! # A sharp pole at a cluster of three sevens -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Moment

theorem Sites.early (h : Sites b P Q f J s M) (hs : 7*s.card = k+1)
    (hn : 2*b+52 ≤ n) (hi : i < 4) (hw : AtIndex P Q (2*b) n i a) : a = 0 := by
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨G,L,hg,ha,he⟩ := c.proper h 1 hs hn (i := i) (by omega) (a := a) (by simpa using hw)
  have hd : nodes s^7 ∣ G := by
    rw [he,one_mul]
    exact dvd_sub (c.dvd h (by omega)) (dvd_mul_right ..)
  by_cases ht : G = 0
  · rwa [ht,coeff_zero,eq_comm] at ha
  have hh := natDegree_le_of_dvd hd ht
  rw [natDegree_pow,nodes_degree] at hh
  omega

theorem cap (g : Routed P Q H z 2 3 96 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩)
    (hc : (group (GD.unitLeading (col H)) 7).card = 3) :
    ∃ (U V : Plane K) (F N : K[X]) (j t : K), t ≠ 0 ∧ t ≠ 1 ∧ Sites 24 U V F j {t,1,0} N ∧
      Box U 8 48 ∧ Box V 12 72 := by
  have p := pattern g.toBranch (by omega) rfl
  have pole {R : Plane K} {A : K[X]} (hp : Top (axis 1) P (↑(2*24:ℕ)))
      (hr : Fraction P Q 48 A R) (hd : A*slice P 48 ≠ 0) :
      slice R 47 ≠ 0 ∧ (A*slice P 48).rootMultiplicity 0 ≤ (slice R 47).rootMultiplicity 0+4 := by
    obtain ⟨U,V,T,W,j,hf,hw,_,hx⟩ := g.toBranch.face_piece hp (by decide)
      (by decide : 3*4+4 = 2*4+8) (by decide : 0 < 100) hr
    obtain ⟨M,h,_⟩ := p.collect hf (by decide)
    have hm : X^4 ∣ slice W (2*24-1) := by
      refine X_pow_dvd_iff.mpr fun i hi => ?_
      rw [slice_coeff]
      exact h.early (k := 20) (by omega) (n := 100) (by decide) hi ⟨T,W,hw,rfl⟩
    obtain ⟨U',V',F,N,j',t,ht,ht',s,hh,_⟩ := h.transform hc
    have ht'' : (slice W (2*24-1)).coeff 4 ≠ 0 := by
      rw [slice_coeff]
      exact fun he => live s ht ht' (n := 100) le_rfl (hh _ ⟨T,W,hw,he⟩)
    obtain ⟨hn,ho⟩ := hx.ramified_order (by decide) hd (by decide : 4 < 100) hm ht''
    exact ⟨hn,by norm_num at ho; omega⟩
  obtain ⟨U,V,j,hf,hU,hV,_⟩ := g.toBranch.sharp_box g.centered (by decide) rfl pole
  obtain ⟨M,h,_⟩ := p.collect hf (by decide)
  obtain ⟨U',V',F,N,j',t,ht,ht',s,_,hp,hq⟩ := h.transform hc
  exact ⟨U',V',F,N,j',t,ht,ht',s,hp hU,hq hV⟩

end J2.Seven360
