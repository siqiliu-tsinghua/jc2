module

public import J2.OneFiftySix.Quartic
public import J2.OneTwentySix.Edge
public import J2.GD.Flux.Transport

/-!
# Quadratic and cubic polynomials with a quartic Jacobian

We retain the nonzero leading coefficient, absence of the cubic term,
and the nonzero linear coefficient in Y under affine normalization.
-/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {e : ℕ} {a t u v z : K}

def source (J A B k d : K) :=
  C J*x K^4+C A*x K^2+C B*x K+C k*y K+C d

structure Box (P : Plane K) (e : ℕ) : Prop where
  left : Bound (axis 0) P e
  right : Bound (axis 1) P (↑(e*3:ℕ))

structure Frame (P Q : Plane K) : Prop where
  first : Box P 2
  second : Box Q 3
  eqn : ∃ J A B k d : K, J ≠ 0 ∧ k ≠ 0 ∧ jac P Q = source J A B k d

theorem Piece.box [CharZero K] (h : Piece P e a t u v) (ha : a ≠ 0) (he : e < 4) :
    Box (result a t u v e P) e := by
  have hw : Bound (dir 1 4) (result a t u v e P) (↑(e*13:ℕ)) := by
    have hx := bound_x K (dir 1 4)
    apply h.cyclic.back_bound.subst
    · exact hx.add ((bound_C _ _).mono (by decide))
    · exact (((bound_y _ _).add (((hx.pow _).C_mul _).mono (by decide))).add
        (((hx.pow _).C_mul _).mono (by decide))).add ((hx.C_mul _).mono (by decide))
  refine ⟨(h.edge ha).1,?_⟩
  intro d hd
  have hh := hw _ hd
  rw [wt_dir] at hh
  rw [wt_axis]
  omega

theorem frame [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 52 2 3 39 13 13 4 13 9 3) :
    ∃ U V : Plane K, Frame U V ∧ (coeffX U 2).natDegree = 6 ∧ (coeffX V 3).natDegree = 9 := by
  obtain ⟨U,V,a,t,u,v,J,ha,hn,hp,hq,hj⟩ := input h
  refine ⟨_,_,⟨hp.box ha (by decide),hq.box ha (by decide),?_⟩,
    (hp.edge ha).2,(hq.edge ha).2⟩
  have he := hp.cyclic.source hq.cyclic (by decide) hj (j := 1) (by decide)
  let k := -J/(↑(4:ℕ):K)
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) (by norm_num)
  refine ⟨k*(a^4)⁻¹,k*b a u,k*c a v,k,0,
    mul_ne_zero hk (inv_ne_zero (pow_ne_zero _ ha)),hk,?_⟩
  have hv : jac (x K+C t) (quartic a u v) = 1 := by simp [jac,quartic,x,y]
  rw [result,result,jac_subst,hv,mul_one,he,pow_one,map_mul,subst_C,subst_y]
  simp only [source,quartic,k,map_mul,map_zero]
  ring

theorem Frame.center (h : Frame P Q) (z : K) :
    Frame (Residue.center z P) (Residue.center z Q) := by
  have shift {U : Plane K} {e : ℕ} (hb : Box U e) : Box (Residue.center z U) e :=
    ⟨hb.left.subst (bound_x _ _) (bound_center (by decide) _),shift_bound hb.right z⟩
  obtain ⟨J,A,B,k,d,hn,hk,he⟩ := h.eqn
  refine ⟨shift h.first,shift h.second,J,A,B,k,d+k*z,hn,hk,?_⟩
  rw [Residue.center,jac_subst,he]
  simp [source,jac,x,y]
  ring

theorem Frame.scale (h : Frame P Q) {s p q : K} (hs : s ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    Frame (dilate 1 s p P) (dilate 1 s q Q) := by
  obtain ⟨J,A,B,k,d,hn,hk,he⟩ := h.eqn
  let r := p*q*s
  have hr := mul_ne_zero (mul_ne_zero hp hq) hs
  refine ⟨⟨h.first.left.dilate _ _ _,h.first.right.dilate _ _ _⟩,
    ⟨h.second.left.dilate _ _ _,h.second.right.dilate _ _ _⟩,
    r*J,r*A,r*B,r*k*s,r*d,mul_ne_zero hr hn,mul_ne_zero (mul_ne_zero hr hk) hs,?_⟩
  rw [dilate,dilate,jac_C_mul_left,jac_C_mul_right,jac_subst,he,
    jac_C_mul_left,jac_C_mul_right,jac_x]
  simp [source,r,y]
  ring

theorem source_rows (J A B k d : K) :
    source J A B k d = x K^4*vertical (Polynomial.C J)+x K^2*vertical (Polynomial.C A)+
      x K^1*vertical (Polynomial.C B)+x K^0*vertical (Polynomial.C k*Polynomial.X+Polynomial.C d) := by
  simp only [source,map_add,map_mul,vertical_C,vertical_X]
  ring

theorem Frame.top (h : Frame P Q) :
    ∃ J : K, J ≠ 0 ∧ 2*coeffX P 2*Polynomial.derivative (coeffX Q 3) -
      3*Polynomial.derivative (coeffX P 2)*coeffX Q 3 = Polynomial.C J := by
  obtain ⟨J,A,B,k,d,hn,hk,he⟩ := h.eqn
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 := fun _ hi => h.second.left.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => h.first.left.coeffX_zero (by omega)
  rw [source_rows] at he
  have h₄ := congrArg (fun g => coeffX g 4) he
  simp only [coeffX_add,coeffX_x_vertical] at h₄
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,coeffX_dy,coeffX_dx] at h₄
  norm_num [hs,ht] at h₄
  exact ⟨J,hn,by linear_combination h₄⟩

end J2.OneFiftySix
