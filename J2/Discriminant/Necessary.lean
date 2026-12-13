module

public import J2.Discriminant.Second
public import J2.Discriminant.Degree

/-! # Two ordinary differential identities on a single polynomial -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Discriminant
open GD

variable {K : Type*} [Field K] {A B T N p q W Z D H F I : Polynomial K}
  {J s u L c : K} {m k n : ℕ}

variable {a b j : K}

def hessian (A : Polynomial K) :=
  2*A*(GD.radial (GD.radial A)-GD.radial A)-GD.radial A^2

def condition (A : Polynomial K) (j a b u : K) :=
  (12*(A*A)-6*(A*GD.radial A)+3*hessian A+
    C j*(-4*(A*A)+3*(A*GD.radial A)))*X^2+
  (C b*(-2*(A*A))+C a*(3*(A*GD.radial A))+C u*(6*hessian A))*X+
  C u^2*(3*hessian A)

theorem scale (A : Polynomial K) (j a b u c : K) :
    condition (C c*A) j a b u = C c^2*condition A j a b u := by
  simp only [condition,hessian,GD.radial,derivative_mul,derivative_C,zero_mul,zero_add]
  ring


set_option maxHeartbeats 650000 in
theorem bound (hs : s ≠ 0) (hf : (4*A*F-D^2).natDegree ≤ A.natDegree)
    (hd : D = line s u*derivative A-C s*A)
    (he : 3*X*(4*F-quad A s u L) =
      (3*C j*X^2+3*C b*X)*derivative A-(4*C j*X+2*C b)*A+C c*X) :
    (condition A (j/s^2) ((b-4*L+2*s*u)/s^2) (b/s^2) (u/s)).natDegree ≤ A.natDegree+2 := by
  have hh : C s^2*condition A (j/s^2) ((b-4*L+2*s*u)/s^2) (b/s^2) (u/s) =
      (3*(4*A*F-D^2)-C c*A)*X^2 := by
    have h₁ : C s^2*C (j/s^2) = C j := by
      rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hs)]
    have h₂ : C s^2*C ((b-4*L+2*s*u)/s^2) = C b-4*C L+2*C s*C u := by
      rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hs)]
      simp [map_ofNat]
    have h₃ : C s^2*C (b/s^2) = C b := by
      rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hs)]
    have h₄ : C s*C (u/s) = C u := by rw [← map_mul,mul_div_cancel₀ _ hs]
    simp only [condition,mul_add,mul_sub,← mul_assoc,h₁,h₂,h₃,← mul_pow]
    simp only [hessian,GD.radial,derivative_mul,derivative_X,hd,line]
    simp only [quad,line] at he
    linear_combination -X*A*he + (6*X*(2*A*(X*(derivative A+X*derivative (derivative A))-
      X*derivative A)-(X*derivative A)^2)*C s+3*(C s*C (u/s)+C u)*
      (2*A*(X*(derivative A+X*derivative (derivative A))-X*derivative A)-
      (X*derivative A)^2))*h₄
  rw [← natDegree_C_mul (pow_ne_zero 2 hs),map_pow,hh]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  apply Nat.add_le_add_right
  rw [← map_ofNat C (n := 3)]
  exact (natDegree_sub_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans hf) (natDegree_C_mul_le ..))

variable [CharZero K]

theorem Angle.necessary (h : Angle A B J) (hd : D.natDegree = A.natDegree)
    (hf : F.natDegree ≤ A.natDegree) (hg : (4*A*F-D^2).natDegree ≤ A.natDegree)
    (hz : D.coeff 0 = u*A.coeff 1)
    (h₁ : D*derivative B+2*A*derivative H-3*derivative D*B-2*derivative A*H = C (J*u))
    (h₂ : D*derivative H-2*derivative D*H+2*A*derivative I-
      derivative A*I-3*derivative F*B = -C (J*L)) :
    ∃ j a b v : K, (condition A j a b v).natDegree ≤ A.natDegree+2 := by
  obtain ⟨s,c,hD,hH⟩ := h.first hd.le hz h₁
  have hs : s ≠ 0 := by
    intro hh
    have := h.da
    rw [hh,map_zero,zero_mul,zero_add,zero_mul,sub_zero] at hD
    rw [hD] at hd
    have hx := natDegree_C_mul_le u (derivative A)
    rw [natDegree_derivative,hd] at hx
    omega
  obtain ⟨j,b,v,hv⟩ := h.second (u := u) (s := s) hf hD hH h₂
  exact ⟨_,_,_,_,bound hs hg hD hv⟩

structure Model (m n : ℕ) (A B : Polynomial K) (j a b u : K) : Prop where
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = m
  db : B.natDegree = n
  za : A.coeff 0 = 0
  zb : B.coeff 0 = 0
  nz : A.coeff 1 ≠ 0
  short : (condition A j a b u).natDegree ≤ m+2
  clock : (theta 3 2 A B).natDegree ≤ 2

omit [CharZero K] in
theorem Angle.model (h : Angle A B J) (ha : A.natDegree = m) (hb : B.natDegree = n)
    (ht : (condition A j a b u).natDegree ≤ A.natDegree+2) :
    Model m n (unitLeading A) (unitLeading B) j a b u := by
  have hh : theta 3 2 A B = -C J*X^2 := by
    rw [theta_eq]
    push_cast
    linear_combination -X*h.eqn
  refine ⟨unit_monic h.na,unit_monic h.nb,(unit_degree h.na).trans ha,
    (unit_degree h.nb).trans hb,by simp [unitLeading,h.za],by simp [unitLeading,h.zb],
    ?_,?_,?_⟩
  · rw [unitLeading,mul_comm,coeff_C_mul]
    exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr h.na)) h.first_ne
  · rw [unitLeading,mul_comm,scale,← map_pow]
    exact (natDegree_C_mul_le ..).trans (by rwa [← ha])
  have h₀ : theta 3 2 (unitLeading A) (unitLeading B) =
      C A.leadingCoeff⁻¹*(C B.leadingCoeff⁻¹*(theta 3 2 A B)) := by
    simp only [unitLeading,theta_eq,derivative_mul,derivative_C]
    ring
  rw [h₀,hh,← map_neg]
  exact (natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans
    ((natDegree_C_mul_le ..).trans (by simp)))

theorem Rows.model [IsAlgClosed K] {P Q : Plane K} (h : Rows P Q J u L a c) :
    ∃ (A B : Polynomial K) (j a b v : K), Model 8 12 A B j a b v := by
  have he := h.source
  have ht := congrArg border he
  rw [border_localJac,TwoRoots.target_eq] at ht
  norm_num at ht
  have h₁ := congrArg (fun P => coeffX P 1) he
  have h₂ := congrArg (fun P => coeffX P 2) he
  simp only [TwoRoots.target,coeffX_add,coeffX_sub,coeffX_x_vertical] at h₁ h₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₂
  norm_num at h₁ h₂
  have da : (border P).natDegree = 8 := by
    simpa only [coeffX_zero] using degree h.small.right h.a₈
  have db : (border Q).natDegree = 12 := by
    simpa only [coeffX_zero] using degree h.big.right h.b₁₂
  have ha : Angle (border P) (border Q) J :=
    ⟨by omega,by omega,h.a₀,h.b₀,h.jn,by linear_combination ht⟩
  obtain ⟨j,a',b,v,hv⟩ := ha.necessary (H := coeffX Q 1) (I := coeffX Q 2) (L := L)
    ((degree h.small.right h.c₈).trans da.symm) ((degree h.small.right h.d₈).trans da.symm).le
    (by rw [da]; exact h.discriminant) h.c₀ (by rw [map_mul]; linear_combination h₁)
    (by rw [map_mul]; linear_combination h₂)
  exact ⟨_,_,_,_,_,_,ha.model da db hv⟩

end J2.Discriminant
