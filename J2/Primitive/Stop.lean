module

public import J2.Primitive.Auxiliary

/-! # A horizontal bound forces a linear clock at every strict cut -/

@[expose] public section
noncomputable section
namespace J2.Primitive
open MvPolynomial

variable {K : Type*} [Field K] {P V : Plane K} {a b d e k r m E T B U : ℤ}
  {p v j : Polynomial K}

theorem horizontal (h : Layer a b T V B v) (hb : 0 < b)
    (hv : Bound (inward 0 1) V (U-T)) :
    B+a*v.natDegree ≤ b*U := by
  have ht := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; omega) h.top.ne
  obtain ⟨t,ht,he⟩ := ht.realized
  obtain ⟨ht,hw⟩ := mem_face_iff.mp ht
  have hl := hv _ ht
  rw [wt_inward] at hw hl
  rw [wt_axis,show profile 1 _ = v from h.row] at he
  rw [← he]
  linear_combination b*hl-hw

variable [CharZero K] [IsAlgClosed K]

theorem stop (hp : Layer a b E P (r*d) p) (hv : Layer a b T V B v)
    (hj : Layer a b (E+T) (localJac E T P V) (m*d+e+a) j)
    (hr : RowRel (r*d) (m*d) p j) (hd : (p.natDegree:ℤ) = r*k)
    (hb : 0 < b) (ha : 0 < a) (hd' : 0 < d) (he : 0 < e)
    (hr' : 0 < r) (hk : 0 < k) (hheavy : d < e*k)
    (hbound : B+a*v.natDegree ≤ (m-r)*(d+a*k)+(e+a)) :
    ∃ z : K, p.rootMultiplicity z = p.natDegree := by
  have hp' := hp.ne hb
  have hv' := hv.ne hb
  have hj' := hj.ne hb
  have hpos := mul_pos hr' hd'
  have hdeg : 0 < p.natDegree := by
    have := mul_pos hr' hk
    omega
  have hle := hj.top.le (hp.jac_bound hv)
  have h₁ : (m-r)*d+e ≤ B := by rw [sub_mul]; omega
  have h₂ : (v.natDegree:ℤ) ≤ (m-r)*k+1 := by
    apply le_of_mul_le_mul_left _ ha
    linear_combination hbound+h₁
  have heq : m*d+e+a = r*d+B+a := by
    by_contra hn
    have hf := (hp.rel hv hj (by omega)).degrees hpos hp' hv' hdeg
    rw [hd] at hf
    have hf' : d*(v.natDegree:ℤ) = B*k := by
      apply mul_left_cancel₀ hr'.ne'
      linear_combination hf
    apply lt_irrefl d
    linear_combination hheavy + k*h₁ + d*h₂ - hf'
  have h₃ := hr.degrees hpos hp' hj' hdeg
  rw [hd] at h₃
  have hdj : (j.natDegree:ℤ) = m*k := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination h₃
  rw [heq] at hj
  have hf := hp.bracket hv
  rw [hj.row,← map_intCast (Polynomial.C : K →+* Polynomial K)] at hf
  have he' : m*d = r*d+B-e := by omega
  rw [he'] at hr
  obtain ⟨S,hS,hclock⟩ := clock_of_stop hp' hv' hj' hpos he (Int.cast_ne_zero.mpr hb.ne') hr hf
  have hh := congrArg Polynomial.natDegree hS
  rw [Polynomial.natDegree_mul hp' hv',Polynomial.natDegree_mul hj' hclock.nonzero] at hh
  rw [sub_mul] at h₂
  exact hclock.linear_root hdeg (by omega)

end J2.Primitive
