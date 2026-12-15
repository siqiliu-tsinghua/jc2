module

public import J2.Octic.Strong
public import J2.TwoTwentyFour.Seventh.Model

/-! # Centering the reversed octic with integral scaling -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial Twisted

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

open TwoTwentyFour.Seventh (scale_poly TopSource)

def form (h a b c d e : Polynomial K) : Plane K :=
  let R := y K^2 + along (4*h)
  R^4 + tail R (16*a) (16*b) (16*c) (16*d) (16*e)

structure Degrees (h a b c d e : Polynomial K) : Prop where
  dh : h.natDegree = 4
  da : a.natDegree ≤ 1
  db : b.natDegree ≤ 3
  dc : c.natDegree ≤ 5
  dd : d.natDegree ≤ 1
  de : e.natDegree ≤ 3
  origin : ∃ m : Polynomial K, m.natDegree = 2 ∧ (b+d*m).natDegree ≤ 1 ∧
    (c+e*m).natDegree ≤ 2

structure Model (Q : Plane K) (h a b c d e : Polynomial K) (J : K) : Prop where
  right : MonicY Q 10
  source : TopSource (form h a b c d e) Q J
  origin : (border (jac (form h a b c d e) Q)).coeff 0 ≠ 0

theorem normalize_coeffs [CharZero K] (dh : h.natDegree = 4) (da : a.natDegree ≤ 1)
    (db : b.natDegree ≤ 1) (dc : c.natDegree ≤ 2) (dd : d.natDegree ≤ 1)
    (de : e.natDegree ≤ 3) (dm : m.natDegree = 2) :
    ∃ H A B C D E, Degrees H A B C D E ∧
      (y K^2+along h)^4 + tail (y K^2+along h) a (b-d*m) (c-e*m) d e =
      form H A B C D E := by
  obtain ⟨H,hH,tH⟩ := scale_poly (by norm_num : (4:K) ≠ 0) h
  obtain ⟨A,hA,tA⟩ := scale_poly (by norm_num : (16:K) ≠ 0) a
  obtain ⟨B,hB,tB⟩ := scale_poly (by norm_num : (16:K) ≠ 0) b
  obtain ⟨F,hF,tF⟩ := scale_poly (by norm_num : (16:K) ≠ 0) c
  obtain ⟨D,hD,tD⟩ := scale_poly (by norm_num : (16:K) ≠ 0) d
  obtain ⟨E,hE,tE⟩ := scale_poly (by norm_num : (16:K) ≠ 0) e
  refine ⟨H,A,B-D*m,F-E*m,D,E,⟨hH.trans dh,by omega,?_,?_,by omega,by omega,m,dm,?_,?_⟩,?_⟩
  · exact (natDegree_sub_le ..).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  · exact (natDegree_sub_le ..).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  · rw [sub_add_cancel]; omega
  · rw [sub_add_cancel]; omega
  · simp only [map_ofNat] at tH tA tB tD tE tF
    rw [tH,tA,tB,tD,tE,tF,form,mul_sub,mul_sub _ F,mul_assoc 16 D,mul_assoc 16 E]

variable [CharZero K] [IsAlgClosed K]

theorem model (h : Normal P Q) :
    ∃ Q h a b c d e J, J ≠ (0:K) ∧ Degrees h a b c d e ∧ Model Q h a b c d e J := by
  obtain ⟨S,z,a,b,c,d,e,hz,he,hs,g,ub,uc,ud,ue⟩ := orders h
  obtain ⟨A,B,D,E,F,da,db,dd,de,df,ht⟩ := g.reflect hs ub uc ud ue
  obtain ⟨l,s,hl,hd,hr⟩ := TwoTwentyFour.Seventh.inverted hs hz he
  let m := C (2:K)⁻¹*l
  have hm : m.natDegree = 2 := by unfold m; rw [natDegree_C_mul (by norm_num),hl]
  have h₁ : l = 2*m := by
    have hn : 2*C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
    change l = 2*(C (2:K)⁻¹*l)
    rw [← mul_assoc,hn,one_mul]
  have h₂ : (s-m^2).natDegree = 4 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_pow,hm]; exact hd),
      natDegree_pow,hm]
  have h₃ : moveBy m (rev 4 S) = y K^2 + along (s-m^2) := by
    change rev 4 S = _ at hr
    rw [hr,h₁,moveBy,map_add,map_add,map_pow,map_mul,subst_along,subst_along,subst_y,
      moveY,map_sub,map_pow,map_mul along 2 m,map_ofNat]
    ring
  obtain ⟨H,U,V,W,G,L,dg,eq⟩ := normalize_coeffs h₂ da db df dd de hm
  have hh : moveBy m (rev 16 P) = form H U V W G L := by
    rw [← eq,ht,← h₃]
    simp only [moveBy,tail,map_add,map_mul,map_pow,map_sub,subst_along,subst_y,moveY]
    ring
  have strong' := (strong h).move m
  rw [hh] at strong'
  obtain ⟨J,hJ,top⟩ := strong'.top
  exact ⟨moveBy m (rev 20 Q),_,_,_,_,_,_,J,hJ,dg,
    monic_move (h.q.invert (δ := 2) h.right.high) m,top,strong'.border_ne⟩

end J2.Octic
