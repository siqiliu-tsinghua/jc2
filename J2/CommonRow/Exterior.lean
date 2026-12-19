module

public import J2.CommonRow.Index
public import J2.Poles.Outer

/-! # The common index controls every exterior order

The derivative of the corrected difference in the second variable still has
the same leading term on every face of positive shifted degree. -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {z J : K} {f : K[X]}
    {F : ℕ → Plane K → Plane K → Plane K} {r s D c B i n l : ℕ}

theorem Index.shear (hi : Index r s D n P Q f i) (hl : 0 < l) (z : K) :
    Index r s D n (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f i := by
  obtain ⟨F,g,he,⟨hn,W,hw,hh⟩,ha⟩ := hi.witness
  refine ⟨hi.pos,hi.bound,hi.primitive,F,g,he,⟨hn,subst (x K) (shiftY l z) W,?_,
    (border_shear W hl z).trans hh⟩,ha⟩
  rw [he.move,hw,map_mul,map_pow,subst_x]

theorem shear_face (h : Face r s D c B P Q f J) (hl : 0 < l) (z : K) :
    Face r s D c B (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    (border_shear _ hl z).trans h.first,(border_shear _ hl z).trans h.second,h.jn,?_⟩
  rw [localJac_subst_y,h.equation]
  simp [shiftY,x,y]

variable [CharZero K]

theorem Expansion.bracket_top {w : Weight} {a b t : ℤ} (e : Expansion r s F)
    (hr : 0 < r) (hp : Top w P a) (hq : Top w Q b) (ha : w 0*↑(r*D:ℕ) < a)
    (he : (r:ℤ)*b = s*a)
    (hj : Top w (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) t) :
    Top w (localJac (↑(r*D:ℕ)) (↑(r*s*D:ℕ)) P (F D P Q)) (↑(r-1:ℕ)*b+t) := by
  induction e with
  | base =>
    have ht := localJac_pow (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q r
    have ht' := localJac_pow (↑(r*D:ℕ)) (↑(r*D:ℕ)) P P s
    rw [← Nat.cast_mul,← mul_assoc] at ht
    rw [← Nat.cast_mul,← mul_assoc,mul_comm s r,
      show localJac (↑(r*D:ℕ)) (↑(r*D:ℕ)) P P = 0 by unfold localJac; ring,mul_zero] at ht'
    rw [localJac_sub,ht,ht',sub_zero,← map_natCast MvPolynomial.C]
    exact ((hq.pow _).C_mul (Nat.cast_ne_zero.mpr hr.ne')).mul hj
  | @sub F u v k _ hk hw α ih =>
    have hc := localJac_correction (i := u) (j := v)
      (E := ↑(r*D:ℕ)) (F := ↑(s*D:ℕ))
      (B := ↑(u*(r*D)+v*(s*D):ℕ)) (by push_cast;rfl)
      (T := ↑(r*s*D:ℕ)) (by
        rw [← hw,add_mul,add_mul,add_assoc,mul_assoc u,mul_assoc v]
        exact_mod_cast Nat.le_add_left _ _) P Q α
    rw [show (↑(r*s*D:ℕ):ℤ) - ↑(u*(r*D)+v*(s*D):ℕ) = ↑(k*D:ℕ) by
      rw [← hw];push_cast;ring,Int.toNat_natCast] at hc
    rw [localJac_sub,hc]
    by_cases hv : v = 0
    · simpa only [hv,Nat.cast_zero,map_zero,zero_mul,mul_zero,sub_zero] using ih
    have hh := (((bound_x K w).pow (k*D)).mul ((hp.bound.pow u).mul
      (((hq.bound.pow (v-1)).mul hj.bound).C_mul (v:K)))).C_mul α
    have ht : (↑(k*D:ℕ):ℤ)*w 0+(u*a+(↑(v-1:ℕ)*b+t)) < ↑(r-1:ℕ)*b+t := by
      rw [Nat.cast_sub (by omega : 1 ≤ v),Nat.cast_sub (by omega : 1 ≤ r)]
      apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg r)
      have hw' : (k:ℤ)+u*r+v*s = r*s := by exact_mod_cast hw
      have hd := mul_lt_mul_of_pos_left ha (Nat.cast_pos.mpr hk : (0:ℤ) < k)
      push_cast at hd ⊢
      linear_combination hd + (v-r:ℤ)*he + a*hw'
    refine ⟨ih.bound.sub (hh.mono ht.le),?_⟩
    rw [map_sub,hh.face_zero ht,sub_zero]
    exact ih.ne

theorem Expansion.bracket_guides (e : Expansion r s F) (h : Face r s D c B P Q f J)
    (hg : Guides P (↑(r*D:ℕ)) Q (↑(s*D:ℕ)) (↑(s*D:ℕ))) :
    Guides P (↑(r*D:ℕ)) (localJac (↑(r*D:ℕ)) (↑(r*s*D:ℕ)) P (F D P Q))
      (↑(r*D:ℕ)+↑(r*s*D:ℕ)-(c:ℤ)) (↑((r-1)*s*D:ℕ)) := by
  intro w a t hw ha hp ht
  have hr := Nat.zero_lt_of_lt h.left
  have hn : Q ≠ 0 := fun hz => pow_ne_zero s h.monic.ne_zero (by rw [← h.second,hz,map_zero])
  obtain ⟨b,hq⟩ := top_exists w hn
  have hs : (r:ℤ)*b = s*a := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.dp.ne' : (D:ℤ) ≠ 0)
    have he := hg hw ha hp hq
    push_cast at he
    linear_combination he
  have hj : Top w (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) (↑((r+s)*D-c:ℕ)*w 0) := by
    rw [h.equation]
    exact ((top_of_homogeneous (MvPolynomial.isWeightedHomogeneous_X K w 0)
      (MvPolynomial.X_ne_zero _)).pow _).C_mul h.jn
  rw [ht.unique (e.bracket_top hr hp hq ha hs hj),Nat.cast_sub h.bound,Nat.cast_mul ((r-1)*s),
    Nat.cast_mul (r-1),Nat.cast_sub hr]
  push_cast
  linear_combination ((r:ℤ)-1)*D*hs

variable [IsAlgClosed K]

/-- In addition to the two divisibilities from the original bracket, every
exterior order is a multiple of the denominator of the common index. -/
theorem Index.outside (hi : Index r s D ((r+s)*D-c) P Q f i)
    (h : Face r s D c B P Q f J)
    (hu : Tall P (↑(r*D:ℕ)) c (f^r)) {w : Weight} {a : ℤ}
    (hw : 0 < w 1) (hx : w 0 ≠ 0) (ha : w 0*↑(r*D:ℕ) < a)
    (hp : Top w P a) (z : K) :
    (↑(r*D:ℕ):ℤ) ∣ i*((faceCol w a P).rootMultiplicity z:ℤ) := by
  obtain ⟨F,g,e,u,_⟩ := hi.witness
  have hr := Nat.zero_lt_of_lt h.left
  have h₀ := hu.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation
  have lk := u.layer (↑(r*s*D:ℕ))
  have lj := (e.jac (P := P) (D := D) (q := 1) hr h.dp h.monic.ne_zero one_ne_zero
    (by rw [map_one,one_mul,h.second]) h.jn h.equation).layer
      (↑(r*D:ℕ)+↑(r*s*D:ℕ))
  rw [← Nat.cast_mul r D] at lj
  have he : (↑(r*D:ℕ):ℤ)+↑(r*s*D:ℕ)-↑((r+s)*D-c:ℕ)-c = ↑((r-1)*s*D:ℕ) := by
    rw [Nat.cast_sub h.bound,Nat.cast_mul ((r-1)*s),Nat.cast_mul (r-1),Nat.cast_sub hr]
    push_cast
    ring
  have hd := e.bracket_guides h h₀.1
  rw [← he] at hd
  have hs : RowRel (↑(r*D:ℕ)) (↑(r*D:ℕ)+↑(r*s*D:ℕ)-↑((r+s)*D-c:ℕ)-c)
      (f^r) (C ((r:K)*1^(r-1)*J)*f^((r-1)*s)) := by
    rw [he,Nat.cast_mul r D,Nat.cast_mul ((r-1)*s)]
    simpa only [map_one,one_mul] using scaled_rel D r ((r-1)*s) (1:K) ((r:K)*1^(r-1)*J) f
  have hg := hu.guide lk lj hs hd
  have hj := hu.divides hg lk lj hd hw hx ha hp z
  rw [sub_mul] at hj
  have h₁ : (↑(r*D:ℕ):ℤ) ∣ ↑(r*s*D:ℕ) := ⟨s,by push_cast;ring⟩
  exact (dvd_sub_right (dvd_mul_of_dvd_left h₁ _)).mp hj

end J2.CommonRow
