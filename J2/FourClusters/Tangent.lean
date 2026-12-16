module

public import J2.FourClusters.Correction
public import J2.GD.Positive.Theta

/-! # An affine determinant controls all deformations preserving the degree bound -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


/-- Scalar multiplication and change of scale of the angular variable. -/
def act (a b : K) (f : K[X]) := C a*f+C b*GD.radial f

theorem act_coeff (a b : K) (f : K[X]) (i : ℕ) :
    (act a b f).coeff i = (a+b*i)*f.coeff i := by
  rw [act,coeff_add,coeff_C_mul,coeff_C_mul,GD.radial_coeff]
  ring

theorem act_le (a b : K) (f : K[X]) : (act a b f).natDegree ≤ f.natDegree :=
  (natDegree_add_le ..).trans (max_le (natDegree_C_mul_le ..)
    ((natDegree_C_mul_le ..).trans (GD.radial_le f)))

theorem det_low (hf : f.natDegree = 9) (hg : g.natDegree = 12)
    (hr : (g^3-f^4).natDegree ≤ 16) (hl : L.natDegree ≤ 9)
    (hd : (3*g^2*M-4*f^3*L).natDegree ≤ 16) :
    (3*f*M-4*g*L).natDegree ≤ 1 := by
  have he : g^2*(3*f*M-4*g*L) = f*(3*g^2*M-4*f^3*L)-4*((g^3-f^4)*L) := by ring
  have ht : (g^2*(3*f*M-4*g*L)).natDegree ≤ 25 := by
    rw [he]
    apply (natDegree_sub_le ..).trans
    apply max_le (natDegree_mul_le.trans (by omega))
    have h₁ : ((g^3-f^4)*L).natDegree ≤ 25 := natDegree_mul_le.trans (by omega)
    rw [← map_ofNat (C : K →+* K[X]) 4]
    exact (natDegree_C_mul_le ..).trans h₁
  by_cases hz : 3*f*M-4*g*L = 0
  · simp [hz]
  rw [natDegree_mul (pow_ne_zero _ (show g ≠ 0 by
    intro he; rw [he,natDegree_zero] at hg; omega)) hz,natDegree_pow,hg] at ht
  omega

variable [CharZero K]

theorem parametrize (hf : f.natDegree = 9) (hl : L.natDegree ≤ 9)
    (hj : J ≠ 0) (he : 3*f*derivative g-4*derivative f*g = C J)
    (hd : (3*f*M-4*g*L).natDegree ≤ 1) :
    ∃ a b c : K, L = act (3*a) b f + C c*derivative f ∧
      M = act (4*a) b g + C c*derivative g := by
  let R := C J⁻¹*(derivative g*L-derivative f*M)
  let D := C J⁻¹*(3*f*M-4*g*L)
  have hh : C J*C J⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hj,map_one]
  have hp : L = 3*R*f+D*derivative f := by
    unfold R D
    linear_combination -C J⁻¹*L*he-L*hh
  have hq : M = 4*R*g+D*derivative g := by
    unfold R D
    linear_combination -C J⁻¹*M*he-M*hh
  have hd' : D.natDegree ≤ 1 := (natDegree_C_mul_le ..).trans hd
  have ht : (R*f).natDegree ≤ 9 := by
    have hl' : (L-D*derivative f).natDegree ≤ 9 :=
      (natDegree_sub_le ..).trans (max_le hl
        (natDegree_mul_le.trans (by have := natDegree_derivative_le f; omega)))
    have ht : R*f = C (3:K)⁻¹*(L-D*derivative f) := by
      rw [hp,add_sub_cancel_right,mul_assoc (3 : K[X]),← mul_assoc,
        ← map_ofNat (C : K →+* K[X]) 3,← map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
    rw [ht]; exact (natDegree_C_mul_le ..).trans hl'
  have hr : R.natDegree = 0 := by
    by_cases h : R = 0
    · simp [h]
    rw [natDegree_mul h (show f ≠ 0 from fun e => by rw [e,natDegree_zero] at hf; omega),hf] at ht
    omega
  have ht' := eq_X_add_C_of_natDegree_le_one hd'
  refine ⟨R.coeff 0,D.coeff 1,D.coeff 0,?_,?_⟩
  · rw [hp,act,GD.radial,map_mul,map_ofNat,← eq_C_of_natDegree_eq_zero hr,← mul_assoc]
    linear_combination derivative f*ht'
  rw [hq,act,GD.radial,map_mul,map_ofNat,← eq_C_of_natDegree_eq_zero hr,← mul_assoc]
  linear_combination derivative g*ht'

theorem tangent (h : EndForm 3 4 3 4 f g u (4*J)) (hu : u ≠ 0) (hj : J ≠ 0)
    (hr : (g^3-f^4).natDegree ≤ 16) (hl : L.natDegree ≤ 9) (h₈ : L.coeff 8 = 0)
    (hd : (3*g^2*M-4*f^3*L).natDegree ≤ 16) :
    ∃ a b : K, L = act (3*a) b f ∧ M = act (4*a) b g := by
  obtain ⟨a,b,c,h₁,h₂⟩ := parametrize h.da hl (mul_ne_zero (by norm_num : (4:K) ≠ 0) hj)
    (by simpa using h.eqn) (det_low h.da h.db hr hl hd)
  have hz : f.coeff 8 = 0 := h.first 8 (by decide) (by decide)
  have ht : f.coeff 9 = u^3 := h.leadA
  rw [h₁,coeff_add,act_coeff,hz,mul_zero,zero_add,coeff_C_mul,coeff_derivative,ht] at h₈
  have hc : c = 0 := (mul_eq_zero.mp h₈).resolve_right (mul_ne_zero (pow_ne_zero _ hu) (by norm_num))
  exact ⟨a,b,by simpa [hc] using h₁,by simpa [hc] using h₂⟩

end J2.FourClusters
