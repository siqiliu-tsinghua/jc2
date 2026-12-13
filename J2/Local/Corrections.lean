module

public import J2.Local.Improve

/-! # Corrections by monomials in the two components -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q U V : Plane K} {E F B T a b A D L : ℤ}
  {w : Weight} {i j : ℕ} {f : Polynomial K}

theorem border_eq_col (P : Plane K) :
    border P = col (face (inward 0 1) 0 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hh : IsWeightedHomogeneous (inward 0 1) (monomial m (P.coeff m)) (wt (inward 0 1) m) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  rw [wt_inward,zero_mul,one_mul,add_zero] at hh
  by_cases hx : m 0 = 0
  · rw [hx,Nat.cast_zero,neg_zero] at hh
    rw [hh.weightedHomogeneousComponent_same,monomial_pair]
    simp [hx]
  · rw [(bound_of_homogeneous hh).face_zero (by omega : -(m 0:ℤ) < 0),monomial_pair]
    simp [hx]

theorem bound_horizontal (P : Plane K) : Bound (inward 0 1) P 0 := by
  intro m _
  rw [wt_inward,one_mul,zero_mul]; omega

theorem layer_border (h : border P = f) (hf : f ≠ 0) (E : ℤ) :
    Layer 0 1 E P E f := by
  rw [border_eq_col] at h
  constructor <;> rw [one_mul,sub_self]
  · exact ⟨bound_horizontal P,fun he => hf (by rw [← h,he,map_zero])⟩
  · exact h

theorem Layer.sub_lower (h : Layer a b E P A f) (hQ : Bound (inward a b) Q (A-b*E-1)) :
    Layer a b E (P-Q) A f := by
  have he : face (inward a b) (A-b*E) (P-Q) = face (inward a b) (A-b*E) P := by
    rw [map_sub,hQ.face_zero (by omega),sub_zero]
  exact ⟨⟨h.top.bound.sub (hQ.mono (by omega)),he.symm ▸ h.top.ne⟩,by rw [he,h.row]⟩

theorem localJac_mul (E F T : ℤ) (P Q V : Plane K) :
    localJac E (F+T) P (Q*V) = localJac E F P Q*V + Q*localJac E T P V := by
  rw [localJac,radial_mul,pderiv_mul,localJac,localJac]; ring

theorem localJac_combination (h : B = i*E+j*F) (P Q : Plane K) :
    localJac E B P (P^i*Q^j) = P^i * (C (j:K) * (Q^(j-1)*localJac E F P Q)) := by
  rw [h,localJac_mul,localJac_pow,localJac_pow,
    show localJac E E P P = 0 by unfold localJac; ring,
    mul_zero,zero_mul,zero_add,map_natCast,mul_assoc (j:Plane K)]

theorem localJac_correction (h : B = i*E+j*F) (ht : B ≤ T) (P Q : Plane K) (c : K) :
    localJac E T P (C c * (x K^(T-B).toNat * (P^i*Q^j))) =
      C c * (x K^(T-B).toNat * (P^i * (C (j:K) * (Q^(j-1)*localJac E F P Q)))) := by
  rw [localJac_C_mul,localJac_pad ht,localJac_combination h]

theorem bound_correction (h : B = i*E+j*F) (ht : B ≤ T)
    (hp : Bound w P (E*a)) (hq : Bound w Q (F*a))
    (hj : Bound w (localJac E F P Q) L) (c : K) :
    Bound w (localJac E T P (C c*(x K^(T-B).toNat * (P^i*Q^j))))
      ((T-B)*w 0 + (B-F)*a+L) := by
  rw [localJac_correction h ht]
  by_cases hz : j = 0
  · rw [hz,Nat.cast_zero,map_zero,zero_mul,mul_zero,mul_zero,mul_zero]
    exact bound_zero _ _
  · have hh := (((bound_x K w).pow (T-B).toNat).mul
      ((hp.pow i).mul (((hq.pow (j-1)).mul hj).C_mul (j:K)))).C_mul c
    apply hh.mono
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht),Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,h]
    exact le_of_eq (by ring)

end J2
