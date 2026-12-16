module

public import J2.IntegralThree.Model
public import J2.IntegralAxis.Transport
public import J2.IntegralAxis.Lower

/-! # The cubic–quartic model at a single octuple site -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {J j h a b c d e : K}
    {A B F G H I M N T R W L : K[X]} {k i n m : ℕ}

/-- The integral angle at the eightfold site is reached in one step. -/
theorem model [IsAlgClosed K] {H : Plane K} {z : K}
    (h : Branch P Q H z 81 3 4 72 9 9 1 9 8 8) :
    ∃ U V : Plane K, ∃ R J, Model 1 8 U V R J := by
  obtain ⟨U,V,L,g⟩ := IntegralAxis.unit h (γ := 10) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 1 1) (by decide)
  obtain ⟨A,hA,rfl,rfl⟩ := IntegralThree.translate path
  exact IntegralThree.model g (hA.trans_ne hz) tie h₀ rfl (by decide) rfl

def shift (L : K[X]) := subst (x K-vertical L) (y K)

omit [CharZero K] in
theorem top (h : Bound (axis 0) P n) (L : K[X]) :
    coeffX (shift L P) n = coeffX P n := by
  rw [show shift L P = Quintic.lift 0 n L P by
    conv_lhs => rw [h.expand_x]
    simp only [shift,Quintic.lift,map_sum,map_mul,map_pow,subst_x,subst_vertical,
      zero_mul,pow_zero,one_mul],Quintic.lift_top]

omit [CharZero K] in
theorem width (h : Bound (axis 0) P n) (L : K[X]) :
    Bound (axis 0) (shift L P) n := by
  apply h.subst _ (bound_y _ _)
  apply (bound_x K _).sub
  apply bound_of_coeffX
  intro i hi
  rw [coeffX_vertical,ite_eq_right]
  intro he
  simp [he,axis] at hi

omit [CharZero K] in
theorem x_shift (h : Bound (axis 0) P 3) (L : K[X]) :
    coeffX (shift L P) 2 = coeffX P 2-3*L*coeffX P 3 ∧
    coeffX (shift L P) 1 = coeffX P 1-2*L*coeffX P 2+3*L^2*coeffX P 3 ∧
    coeffX (shift L P) 0 = coeffX P 0-L*coeffX P 1+L^2*coeffX P 2-L^3*coeffX P 3 := by
  have hh := congrArg (shift L) h.expand_x
  simp only [shift,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,
    map_mul,map_pow,subst_x,subst_vertical] at hh
  have hx : ∀ j, coeffX (x K) j = if j = 1 then 1 else 0 := by
    intro j
    simpa using coeffX_x_vertical (1:K[X]) 1 j
  have hp : ∀ i, coeffX ((x K-vertical L)^(i+1)) 0 = (-L)^(i+1) := by
    intro i;rw [coeffX_zero,map_pow,map_sub,border_x,border_vertical,zero_sub]
  have h₁ : ∀ i j, coeffX ((x K-vertical L)^(i+1)) (j+1) =
      coeffX ((x K-vertical L)^i) j-L*coeffX ((x K-vertical L)^i) (j+1) := by
    intro i j
    have ht := coeffX_pad ((x K-vertical L)^i) 1 j
    rw [pow_one,add_comm 1] at ht
    rw [pow_succ',sub_mul,coeffX_sub,ht,coeffX_vertical_mul]
  unfold shift
  rw [hh]
  simp only [coeffX_add,coeffX_mul_vertical]
  have ho (j : ℕ) : coeffX (1:Plane K) j = if j = 0 then 1 else 0 := by
    simpa using coeffX_vertical (1:K[X]) j
  norm_num [h₁,hp,ho,coeffX_sub,hx,coeffX_vertical]
  constructor
  · ring
  constructor <;> ring

omit [CharZero K] in
theorem straighten (h : Model 1 8 P Q R J) :
    ∃ L : K[X], ∃ j : K, L.natDegree = 1 ∧ j ≠ 0 ∧
      jac (shift L P) (shift L Q) = MvPolynomial.C j*x K^6 := by
  let a := R.coeff 1
  let b := R.coeff 0
  have ha : a ≠ 0 := by
    unfold a
    rw [← h.degree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [h.degree];decide : 0 < R.natDegree))
  let L := C a⁻¹*(X+C b)
  refine ⟨L,J*a^6,by unfold L; rw [natDegree_C_mul (inv_ne_zero ha)];simp,
    mul_ne_zero h.jn (pow_ne_zero _ ha),?_⟩
  have he : along R = MvPolynomial.C a*x K+MvPolynomial.C b := by
    have ht : R = C a*X+C b := eq_X_add_C_of_natDegree_le_one h.degree.le
    rw [ht,map_add,map_mul,along_C,along_X,along_C]
  have hc : y K + (MvPolynomial.C a*(x K-vertical L)+MvPolynomial.C b) =
      MvPolynomial.C a*x K := by
    have ht : MvPolynomial.C a * vertical L = y K+MvPolynomial.C b := by
      rw [← vertical_C,← map_mul,show C a*L = X+C b by
        unfold L; rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul],
        map_add,vertical_X,vertical_C]
    linear_combination -ht
  clear_value L
  rw [shift,jac_subst,h.source,he]
  simp only [map_mul,map_pow,map_add,subst_y,subst_x,subst_C,hc,mul_pow]
  rw [jac_y,map_sub,vertical_dx,sub_zero]
  simp [x]
  ring

structure Window (A B F G H I M N : K[X]) (j : K) : Prop where
  jn : j ≠ 0
  angle : Rows A B F G H I M N j 0 0 0
  da : A.natDegree = 24
  db : B.natDegree = 32
  df : F.natDegree = 25
  dh : H.natDegree ≤ 26
  dm : M.natDegree ≤ 27
  second : (3*A*H-F^2).natDegree ≤ 32
  third : (27*A^2*M-9*A*F*H+2*F^3).natDegree ≤ 48

theorem window (h : Model 1 8 P Q R J) : ∃ A B F G H I M N : K[X], ∃ j, Window A B F G H I M N j := by
  obtain ⟨L,j,hl,hj,he⟩ := straighten h
  have hv := rows (width h.first.bound L) (width h.second.bound L)
    (j := j) (h := 0) (U := 0) (V := 0)
  rw [← vertical_C,mul_comm] at he
  have ht := hv (by rw [he,coeffX_x_vertical,ite_eq_left rfl])
    (by rw [he,coeffX_x_vertical,ite_eq_right (by decide),map_zero])
    (by rw [he,coeffX_x_vertical,ite_eq_right (by decide)])
    (by rw [he,coeffX_x_vertical,ite_eq_right (by decide)])
  rw [top h.first.bound,top h.second.bound] at ht
  obtain ⟨hf,hh,hm⟩ := x_shift h.first.bound L
  rw [hf,hh,hm] at ht
  have ha : (coeffX P 3).natDegree = 24 := h.first.degree
  have hu : (coeffX P 2).natDegree < 24 := h.first.low _ (by decide)
  have hv : (coeffX P 1).natDegree < 24 := h.first.low _ (by decide)
  have hw : (coeffX P 0).natDegree < 24 := h.first.low _ (by decide)
  refine ⟨_,_,_,_,_,_,_,_,_,hj,ht,ha,h.second.degree,?_,?_,?_,?_,?_⟩
  · have h₁ : (3*L*coeffX P 3).natDegree = 25 := by
      rw [mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),natDegree_mul
        (ne_zero_of_natDegree_gt (by omega : 0 < L.natDegree))
        (ne_zero_of_natDegree_gt (by omega : 0 < (coeffX P 3).natDegree)),hl,ha]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega),h₁]
  · compute_degree!
    omega
  · rw [coeffX_zero] at hw
    compute_degree!
    omega
  · convert h.centered.second using 2
    unfold IntegralAxis.second
    ring
  · convert h.centered.third using 2
    unfold IntegralAxis.third
    ring

end J2.AxisEight
