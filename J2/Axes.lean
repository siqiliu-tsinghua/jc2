module

public import J2.NextFace

/-! # Pure powers on the coordinate axes -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

/-- The weight of a term in just one variable. -/
def axis (i : Fin 2) : Weight := fun j => if j = i then 1 else 0

@[simp] theorem axis_self (i : Fin 2) : axis i i = 1 := by simp [axis]
@[simp] theorem wt_axis (i : Fin 2) (m : Exponent) : wt (axis i) m = (m i : ℤ) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> simp [wt_pair,axis]

theorem exp_single_of_other_zero {i j : Fin 2} (h : i ≠ j)
    {m : Exponent} (hz : m j = 0) : m = Finsupp.single i (m i) := by
  ext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with rfl|rfl
  · rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h),hz]

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {a b : ℤ}

theorem const_partial (P : Plane K) (i : Fin 2) :
    constantCoeff (pderiv i P) = P.coeff (Finsupp.single i 1) := by
  rw [constantCoeff_eq,coeff_pderiv]; simp

theorem Keller.linear_term (h : Keller P Q) (i : Fin 2) :
    Finsupp.single i 1 ∈ P.support ∨ Finsupp.single i 1 ∈ Q.support := by
  obtain ⟨c,hc,hj⟩ := h
  have he := congrArg (constantCoeff : Plane K →+* K) hj
  simp only [jac,map_sub,map_mul,const_partial,constantCoeff_C] at he
  by_contra! hn
  simp only [mem_support_iff,not_ne_iff] at hn
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> simp [hn.1,hn.2] at he <;> exact hc he.symm

theorem Keller.partial_unit (h : Keller P Q) {i j : Fin 2} (hij : i ≠ j)
    (hz : pderiv i P = 0) : IsUnit (pderiv j P) := by
  obtain ⟨c,hc,hj⟩ := h
  have hu : IsUnit (jac P Q) := by
    rw [hj]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  have hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [jac,hz,zero_mul,zero_sub] at hu
    replace hu := hu.neg
    rw [neg_neg] at hu
    exact (IsUnit.mul_iff.mp hu).1
  · rw [jac,hz,zero_mul,sub_zero] at hu
    exact (IsUnit.mul_iff.mp hu).1

variable [CharZero K]

theorem Keller.partial_ne (h : Keller P Q) (hn : ¬ IsAuto P Q) (i : Fin 2) :
    pderiv i P ≠ 0 := by
  intro hz
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, i ≠ j := ⟨1-i,by omega⟩
  have hu := h.partial_unit hj hz
  have hd := totalDegree_le_of_dvd_of_isDomain (hu.dvd : pderiv j P ∣ 1) one_ne_zero
  rw [totalDegree_one] at hd
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  exact hn (h.of_constant_partial j (fun h₀ => hu.ne_zero (by rw [he,h₀,map_zero])) he)

theorem Keller.axis_term (h : Keller P Q) (hn : ¬ IsAuto P Q) (i : Fin 2) :
    ∃ n : ℕ, 0 < n ∧ Finsupp.single i n ∈ P.support := by
  by_contra! hf
  have hQ := (h.linear_term i).resolve_left (hf 1 (by decide))
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, i ≠ j := ⟨1-i,by omega⟩
  have hb : Bound (-axis j) P 0 := by
    intro m hm
    rw [wt_neg,wt_axis]; omega
  have he : Bound (axis i) (face (-axis j) 0 P) 0 := by
    intro m hm
    obtain ⟨hm',he⟩ := mem_face_iff.mp hm
    rw [wt_neg,wt_axis] at he
    rw [wt_axis]
    by_contra! hpos
    exact hf (m i) (by omega) ((exp_single_of_other_zero hj (m := m) (by omega)) ▸ hm')
  have hn' : ¬Bound (axis i) P 0 := by
    intro h'
    obtain ⟨m,hm⟩ := support_nonempty.mpr (h.partial_ne hn i)
    have := h' _ (mem_of_pderiv hm)
    simp [wt_axis] at this
    omega
  obtain ⟨u,t,hu,ht,hb',m,hm,hpos⟩ := hb.next he hn'
  rw [mul_zero,mul_zero,add_zero] at hm hb'
  let z := blend (-axis j) (axis i) u t
  obtain ⟨b,hq⟩ := top_exists z (nonzero_of_jac_ne h.jac_ne)
  have hqi := hq.bound _ hQ
  rw [wt_single] at hqi
  have hgap : z 0 + z 1 < b + 0 := by
    have hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [z,blend,axis] at hqi ⊢ <;> omega
  have hh := h.swap.face_jac_zero hq.bound hb' hgap
  have hbn : b ≠ 0 := by
    simp [z,blend,axis,hj] at hqi
    omega
  have hc := commuting_weight_zero (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    hq.ne hbn hh
  have hm' : m ≠ 0 := fun h₀ => by simp [h₀] at hpos
  change m ∈ (face z 0 P).support at hm
  rw [hc,mem_support_iff,coeff_C,ite_eq_right (Ne.symm hm')] at hm
  exact hm rfl

theorem Keller.axis_le (h : Keller P Q) (hn : ¬ IsAuto P Q)
    (hp : Bound w P a) (i : Fin 2) (hi : 0 < w i) : w i ≤ a := by
  obtain ⟨n,hpos,hn⟩ := h.axis_term hn i
  have he := hp _ hn
  rw [wt,Finsupp.weight_single,nsmul_eq_mul] at he
  exact (le_mul_of_one_le_left hi.le (show (1:ℤ) ≤ n by omega)).trans he

end J2
