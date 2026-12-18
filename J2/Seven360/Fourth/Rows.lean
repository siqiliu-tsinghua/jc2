module

public import J2.Seven360.Fourth.Move

/-! # The four principal parts and their first derivatives -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


structure Moves (M A N H L : K[X]) (z g u w : K) : Prop where
  mother : 2*((derivative M).eval z+7*g*M.eval z) = 13*w*M.eval z
  fifth : 2*((derivative N).eval z-3*g*N.eval z) = -2*u*A.eval z-7*w*N.eval z
  sixth : 2*((derivative H).eval z-5*g*H.eval z) = -6*u*N.eval z-11*w*H.eval z
  seventh : 2*((derivative L).eval z-7*g*L.eval z) = -10*u*H.eval z-15*w*L.eval z

structure Rows (Z : Plane K) (T A N H L : K[X]) : Prop where
  lead : coeffX Z 4 = T^6*A
  first : coeffX Z 5 = T^4*N
  second : coeffX Z 6 = T^2*H
  third : coeffX Z 7 = L

variable [CharZero K] [IsAlgClosed K]

theorem rows (t : Grid P Q Z s) (h : Sites n P Q f J s M) :
    ∃ A N H L, Rows Z (nodes s) A N H L := by
  obtain ⟨A,ha⟩ := t.dvd h (i := 4) (k := 6) (by decide)
  obtain ⟨N,hn⟩ := t.dvd h (i := 5) (k := 4) (by decide)
  obtain ⟨H,hh⟩ := t.dvd h (i := 6) (k := 2) (by decide)
  exact ⟨_,_,_,_,ha,hn,hh,rfl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem initial (t : Grid P Q Z s) (h : Sites n P Q f J s M) :
    coeffX Z 0 = nodes s^14*M := by
  have hh := coeffX_eq t.relation (by decide : 0 < 8)
  simp only [coeffX_zero,map_mul,h.first,h.second,Seven348.Cleared.den,border_vertical] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 h.monic.ne_zero)
  rw [coeffX_zero,← hh,h.factor]
  ring

theorem moves (t : Grid P Q Z s) (h : Sites n P Q f J s M)
    (p : EndSite (nodes s) z ε g) (hz : z ∈ s) (r : Rows Z (nodes s) A N H L) :
    ∃ u w, Moves M A N H L z g u w := by
  have a := t.site h hz p.simple.symm
  obtain ⟨u,w,c,hc⟩ := tangent_row t hz p a
  obtain ⟨h₀,h₁,h₂,h₃⟩ := response hc (line_le a.z _)
  have hM := p.radial a (initial t h) (by decide) rfl c
  have hN := p.radial a r.first (by decide) rfl c
  have hH := p.radial a r.second (by decide) rfl c
  have hL := p.radial a (i := 7) (k := 0) (B := L) (by simpa using r.third) (by decide) rfl c
  have hA : (TwoTwentyEight.line 14 0 (MvPolynomial.C (ε^7)⁻¹*center z Z)).coeff 6 =
      (ε^7)⁻¹*ε^6*A.eval z := by
    rw [line_entry (d := 14) a.z (i := 0) (j := 6) (k := 4) rfl,entry_scale,(p.entries r.lead).1,mul_assoc]
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.reduceAdd] at hM hN hH hL
  rw [hM.1,hM.2] at h₀
  rw [hA,hN.1,hN.2] at h₁
  rw [hN.1,hH.1,hH.2] at h₂
  rw [hH.1,hL.1,hL.2] at h₃
  have he := p.unit
  field_simp at h₀ h₁ h₂ h₃
  refine ⟨ε^2*u,w,?_,?_,?_,?_⟩
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂
  linear_combination h₃

end Fourth

end J2.Seven360
