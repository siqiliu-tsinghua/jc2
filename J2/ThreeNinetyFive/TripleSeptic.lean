module

public import J2.ThreeNinetyFive.TriplePair

/-! # Two coprime equations for the normalized third root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F L W S T : K[X]} {x y z a b c d u v J w : K}

omit [IsAlgClosed K] in
theorem incompatible (h₁ : septic x = 0 ∨ 6*septic x = 1)
    (h₂ : septic x = septic (1-x)) : False := by
  unfold septic at *
  rcases h₁ with h|h
  · apply one_ne_zero (α:=K)
    linear_combination
      ((-168*x^6+1092*x^5-2702*x^4+2849*x^3-875*x^2-500)*h+
       (-168*x^6-84*x^5+238*x^4+399*x^3-140*x^2-441*x-304)*(h-h₂))/2000
  apply one_ne_zero (α:=K)
  linear_combination
    ((-1524180*x^6+9907170*x^5-24513552*x^4+25845666*x^3-7971684*x^2+163758*x-4776169)*h+
     (-1524180*x^6-762090*x^5+2159598*x^4+3620442*x^3-1306998*x^2-4093950*x-2868991)*
       (h-6*h₂))/122273216

omit [IsAlgClosed K] [CharZero K] in
theorem split (hx : W.eval x = c*L.eval x) (hy : W.eval y = c*L.eval y)
    (hxy : x ≠ y) (hl : L.natDegree ≤ 3) (hw : W.natDegree ≤ 3) :
    ∃ T : K[X], T.natDegree ≤ 1 ∧ W = C c*L + (X-C x)*(X-C y)*T := by
  have h : (X-C x)*(X-C y) ∣ W-C c*L := by
    apply (pairwise_coprime_X_sub_C (s:=id) Function.injective_id hxy).mul_dvd
    · exact dvd_iff_isRoot.mpr (by simp [IsRoot,hx])
    · exact dvd_iff_isRoot.mpr (by simp [IsRoot,hy])
  obtain ⟨T,ht⟩ := h
  refine ⟨T,?_,by rw [add_comm,← ht,sub_add_cancel]⟩
  by_cases hn : T = 0
  · simp [hn]
  have hd := natDegree_sub_le W (C c*L)
  have hr := natDegree_C_mul_le c L
  rw [ht,natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hn,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,
    natDegree_X_sub_C] at hd
  omega

omit [IsAlgClosed K] in
theorem pair (he : Relation ((X-C x)*(X-C y)*(X-C z)) L W = 1)
    (hl : L.natDegree ≤ 3) (hw : W.natDegree ≤ 3) (hxy : x ≠ y)
    (hx : W.eval x = c*L.eval x) (hy : W.eval y = c*L.eval y)
    (hz : W.eval z = d*L.eval z) (hu : u ≠ 0)
    (hc : c = u ∨ c = 6*u) (hd : d = u ∨ d = 6*u) : False := by
  obtain ⟨T,ht,hh⟩ := split hx hy hxy hl hw
  have h₁ := seventh he hxy ht hh hz
  rw [mul_comm (X-C x) (X-C y)] at he hh
  have h₂ := seventh he hxy.symm ht hh hz
  rw [show (y-z)/(y-x) = 1-(x-z)/(x-y) by
        have hp := sub_ne_zero.mpr hxy
        have hq := sub_ne_zero.mpr hxy.symm
        field_simp; ring] at h₂
  have hn : 25*d*c ≠ 0 := by rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> simp [hu]
  apply incompatible (x:=(x-z)/(x-y)) _ (mul_left_cancel₀ hn (h₁.symm.trans h₂))
  have ha : d = c ∨ d = 6*c ∨ c = 6*d := by
    rcases hc with hc|hc <;> rcases hd with hd|hd <;> simp [hc,hd]
  rcases ha with rfl|rfl|rfl
  · left
    exact (mul_eq_zero.mp (by simpa using h₁.symm : 25*d*d*septic ((x-z)/(x-y)) = 0)).resolve_left hn
  · right
    apply mul_left_cancel₀ hn
    linear_combination -6*h₁
  right
  apply mul_left_cancel₀ hn
  linear_combination -6*h₁

end J2.ThreeNinetyFive.Triples
