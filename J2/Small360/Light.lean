module

public import J2.Small360.Allocation
public import J2.RationalMoment.Segment
public import J2.Transfer.Branch

/-! # A light horizontal site cannot attain both pole bounds -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors

theorem position (h : Horizontal P Q T 2 3 100 20)
    (ht : (row T).rootMultiplicity t = 5) (ha : a ≠ 0) :
    let U := MvPolynomial.C a*translateX t P
    ∃ (u v : ℤ) (E : ℕ) (w : K), v < 0 ∧ 10*v+40*u = E ∧ 0 < E ∧
      Bound (dir v u) U E ∧ (slice U 40).coeff 10 ≠ 0 ∧
      0 < (faceCol (dir v u) E U).rootMultiplicity w ∧
      (faceCol (dir v u) E U).rootMultiplicity w ≤ 10 := by
  have n := h.translate t
  obtain ⟨_,_,hr⟩ := Opposite.first_slope n.minimal n.data.left_pos
    (by rw [ht]; decide : 0 < (row T).rootMultiplicity t)
    (n.minimal.horizontal n.left) (h.bottom t)
  obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hr
  rw [ht] at hs
  obtain ⟨p,q,l,e⟩ := hs.segment hc n.minimal n.data
  have hp := (e.negative_data n.minimal n.data (by decide)).2.1
  have hu := e.up'
  have hv := e.vp'
  let E := 2*(u*20-v*5)
  have he : (E:ℤ) = ↑(2:ℕ)*((u:ℤ)*20-v*5) := by unfold E;omega
  have hw : dir (-(v:ℤ)) u = mixed u v := by funext i; fin_cases i <;> simp
  obtain ⟨L,g,hd⟩ := e.column_orbits
  have hl := e.pos
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root L (by rw [degree_eq_natDegree g.ne,hd]; simp;omega)
  obtain ⟨w,_,hh⟩ := g.realize x (by rintro rfl;exact g.nz hx)
  have hx' := (rootMultiplicity_pos g.ne).mpr hx
  have hm := (order_le_degree L x).trans_eq hd
  have := e.width
  have := Nat.le_mul_of_pos_left l hu
  dsimp only
  refine ⟨u,-(v:ℤ),E,w,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [hw,he];exact hs.top.bound.C_mul a
  · rw [slice_scale,coeff_C_mul,slice_coeff]
    exact mul_ne_zero ha (MvPolynomial.mem_support_iff.mp hs.corner_mem)
  rw [hw,he,faceCol,face_C_mul]
  change 0 < (col (MvPolynomial.C a*_)).rootMultiplicity w ∧
    (col (MvPolynomial.C a*_)).rootMultiplicity w ≤ 10
  rw [map_mul,col_C]
  erw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) g.full_ne),
    rootMultiplicity_C,zero_add,hh]
  omega

def Exact (A : K[X]) (M : ℕ → K[X]) (k : ℕ) (t : K) : Prop :=
  (principal M k).det ≠ 0 ∧
  4*(principal M k).det.rootMultiplicity t+k*k ≤ 4*k*A.rootMultiplicity t

theorem light (h : Horizontal P Q T 2 3 100 20)
    (ht : (row T).rootMultiplicity t = 5) (ha : a ≠ 0)
    (hy : Bound (axis 1) U (↑(40:ℕ))) (hj : Keller U V)
    (he : U = MvPolynomial.C a*P)
    (hr : Rows U V 40 9 A M) (hd : A*slice U 40 ≠ 0)
    (h₄ : Exact (A*slice U 40) M 4 t) (h₁₀ : Exact (A*slice U 40) M 10 t) : False := by
  obtain ⟨u,v,E,w,hv,he',hE,hp,hc,h₀,hl⟩ := position h ht ha
  have hh : translateX t U = MvPolynomial.C a*translateX t P := by rw [he,map_mul,translateX,subst_C]
  rw [← hh] at hp hc h₀ hl
  have hr' := hr.translate t
  have hd' : A.comp (X+C t)*slice (translateX t U) 40 ≠ 0 := by
    rw [slice_translateX,← mul_comp]
    exact mt comp_X_add_C_eq_zero_iff.mp hd
  have hs (k : ℕ) (hk : k ≤ 10) (g : Exact (A*slice U 40) M k t) :
      40 ∣ k*(faceCol (dir v u) E (translateX t U)).rootMultiplicity w := by
    refine finite_share hr' (hy.translateX_y t) ((translateX_keller t).comp hj)
      hp hv he' hc hd' hk ?_ ?_ hE w
    · rw [principal,shifted]
      exact mt comp_X_add_C_eq_zero_iff.mp g.1
    rw [principal,shifted,slice_translateX,← mul_comp]
    have hh : (derivative (X+C t)).eval 0 ≠ 0 := by simp
    erw [order_comp g.1 hh,order_comp hd hh,eval_add,eval_X,eval_C,zero_add]
    exact g.2
  have := hs 4 (by decide) h₄
  have := hs 10 (by decide) h₁₀
  omega

end J2.Small360
