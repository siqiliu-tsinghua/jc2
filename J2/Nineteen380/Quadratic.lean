module

public import J2.IntegralThree.Model
public import J2.IntegralTwo.Model
public import J2.IntegralTwo.Rows

/-! # The orbit of order six and the folded quadratic pair -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial IntegralAxis IntegralTwo

variable {K : Type*} [Field K] {P Q H₀ : Plane K} {J j h s u a b c d r t z : K}
    {R A B F G H I M N U V W T : Polynomial K}

theorem quadratic [CharZero K] [IsAlgClosed K]
    (g : Branch P Q H₀ z 76 2 5 57 19 19 6 19 13 3) :
    ∃ (U V : Plane K) (R : Polynomial K) (J : K), QuadraticPair 6 3 U V R J := by
  obtain ⟨U,V,L,h⟩ := unit g (γ := 25) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero g
  have h₀ : (GD.unitLeading (col H₀)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit g
  obtain ⟨_,_,path,_,tie⟩ := (h.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 6 1) (by decide)
  obtain ⟨A,hA,rfl,rfl⟩ := IntegralThree.translate path
  have hn := hA.trans_ne hz
  obtain ⟨R,W,b,hd,hb,hv,hw⟩ := IntegralThree.bend tie.ap hn
  have hp := IntegralThree.bound tie.ap hn hb hv hw h.low h.a.grid (n := 2*3) (e := 2)
    (by decide) (by simpa using tie.first)
  have hq := IntegralThree.bound tie.ap hn hb hv hw h.high h.b.grid (n := 5*3) (e := 5)
    (by decide) (by simpa using tie.second)
  obtain ⟨F,G,J,hM⟩ := model_of_bounds h tie.ap hd hp hq h₀ (k := 3) rfl (by decide) rfl
  exact ⟨_,_,_,_,hM⟩

theorem data_rows (m : QuadraticPair 6 3 P Q R J) :
    ∃ j h a b c d t : K, j ≠ 0 ∧
    IntegralTwo.System (coeffX P 2) (coeffX Q 5) (coeffX P 1) (coeffX Q 4)
      (coeffX P 0) (coeffX Q 3) (coeffX Q 2) j h (C a) (C b) ∧
    coeffX (jac P Q) 0 = C J*(X+C c) ∧ coeffX (jac P Q) 1 = C t ∧
    coeffX (jac P Q) 2 = C d := by
  have hd : R.coeff 6 ≠ 0 := by
    rw [← m.degree,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by rw [m.degree]; decide)
  have he : jac P Q = pile (C J*(X+C (R.coeff 0))) (C (J*R.coeff 1)) (C (J*R.coeff 2))
      (C (J*R.coeff 3)) (C (J*R.coeff 4)) (C (J*R.coeff 5)) (C (J*R.coeff 6)) := by
    rw [m.source,show 3-2 = 1 by decide,pow_one,pile]
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow,m.degree]
    norm_num [Finset.sum_range_succ]
    ring
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := read_pile _ _ _ _ _ _ _ he
  refine ⟨_,_,_,_,_,_,J*R.coeff 1,mul_ne_zero m.jn hd,
    IntegralTwo.rows m.first.bound m.second.bound h₀ h₁ h₂ h₃,h₅,?_,h₄⟩
  simp only [he,pile,coeffX_add,coeffX_x_vertical]
  norm_num

theorem final_rows (m : QuadraticPair 6 3 P Q R J)
    (h₀ : coeffX (jac P Q) 0 = C J*(X+C c))
    (h₁ : coeffX (jac P Q) 1 = C t) (h₂ : coeffX (jac P Q) 2 = C d)
    (he : derivative (coeffX P 0) = 0) :
    coeffX P 1 * derivative (coeffX Q 0) = C J*(X+C c) ∧
    2*coeffX P 2*derivative (coeffX Q 0)+br 1 1 (coeffX P 1) (coeffX Q 1) = C t ∧
    br 2 1 (coeffX P 2) (coeffX Q 1)+br 1 2 (coeffX P 1) (coeffX Q 2) = C d := by
  have hz : coeffX P 3 = 0 := m.first.bound.coeffX_zero (by decide)
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx,he,hz] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  refine ⟨by simpa using h₀,?_,?_⟩ <;> norm_num [br]
  · linear_combination h₁
  linear_combination h₂

end J2.Nineteen380
