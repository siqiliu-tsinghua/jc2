module

public import J2.IntegralAxis.Translate
public import J2.GD.Jet.Agree
public import J2.GD.Reflection

/-! # The affine action on the reversed polynomials and a gain of one coefficient -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem mirror_succ (ha : A.natDegree ≤ n) :
    reflect (n+1) A = X*reflect n A := by
  have h := reflect_mul A (C 1) ha (by simp : (C (1:K)).natDegree ≤ 1)
  rw [reflect_C,map_one,mul_one,one_mul,pow_one,mul_comm _ X] at h
  exact h

theorem mirror_X (ha : A.natDegree ≤ n) :
    reflect (n+1) (X*A) = reflect n A := by
  have h := reflect_mul X A (by simp : (X:Polynomial K).natDegree ≤ 1) ha
  have hr : reflect 1 (X:Polynomial K) = 1 := by
    simp
  rw [add_comm,hr,one_mul] at h
  exact h

theorem mirror_derivative (ha : A.natDegree ≤ n) (hn : 0 < n) :
    reflect n (derivative A) = X*((n:Polynomial K)*reflect n A-D (reflect n A)) := by
  rw [← GD.reflect_radial ha]
  obtain _|n := n
  · omega
  have hd := (natDegree_derivative_le A).trans (by omega : A.natDegree-1 ≤ n)
  rw [GD.radial,mirror_X hd,mirror_succ hd]

def spin (n i : ℕ) (s u : K) (f : Polynomial K) :=
  C s*((i:Polynomial K)*f-D f)+X*(C u*((n:Polynomial K)*f-D f))

theorem mirror_flow (ha : A.natDegree ≤ n) (hn : 0 < n) (he : n = i*k+m)
    (s u : K) : reflect n (flow k i s u A) = spin n m s u (reflect n A) := by
  rw [flow,add_mul,mul_assoc,← GD.radial,reflect_sub,reflect_add,reflect_C_mul,
    reflect_C_mul,reflect_C_mul,GD.reflect_radial ha,mirror_derivative ha hn]
  simp only [spin,he,Nat.cast_add,Nat.cast_mul,map_mul,map_natCast]
  ring

theorem spin_mul (n m i l : ℕ) (s u : K) (f g : Polynomial K) :
    spin (n+m) (i+l) s u (f*g) = spin n i s u f*g + f*spin m l s u g := by
  simp only [spin,GD.radial,derivative_mul,Nat.cast_add]
  ring

theorem spin_add (n i : ℕ) (s u : K) (f g : Polynomial K) :
    spin n i s u (f+g) = spin n i s u f + spin n i s u g := by
  simp only [spin,GD.radial,map_add]
  ring

theorem spin_nat (n i l : ℕ) (s u : K) (f : Polynomial K) :
    spin n i s u ((l:Polynomial K)*f) = l*spin n i s u f := by
  simp only [spin,GD.radial,derivative_mul,derivative_natCast]
  ring

theorem spin_coeff (n i : ℕ) (s u : K) (f : Polynomial K) (l : ℕ) :
    (spin n i s u f).coeff (l+1) =
    ((i:K)-(l+1))*s*f.coeff (l+1)+((n:K)-l)*u*f.coeff l := by
  rw [spin,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,coeff_sub,coeff_sub,
    GD.radial_coeff,GD.radial_coeff,coeff_natCast_mul,coeff_natCast_mul,Nat.cast_succ]
  ring

@[simp] theorem spin_zero (n i : ℕ) (s u : K) (f : Polynomial K) :
    (spin n i s u f).coeff 0 = i*s*f.coeff 0 := by
  simp only [spin,coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_sub,coeff_natCast_mul,GD.radial_coeff]
  ring

theorem spin_congr (h : Agree q f g) (n i : ℕ) (s u : K) :
    Agree q (spin n i s u f) (spin n i s u g) :=
  ((Agree.refl _).mul (((Agree.refl _).mul h).sub h.radial)).add
    ((Agree.refl _).mul ((Agree.refl _).mul (((Agree.refl _).mul h).sub h.radial)))

theorem spin_lift (h : Agree q f g) (n : ℕ) (s u : K) :
    Agree (q+1) (spin n q s u f) (spin n q s u g) := by
  apply Agree.of_coeff
  rintro (_|l) hl
  · by_cases hq : q = 0
    · simp [hq]
    rw [spin_zero,spin_zero,h.coeff (by omega : 0 < q)]
  rw [spin_coeff,spin_coeff,h.coeff (by omega : l < q)]
  by_cases he : q = l+1
  · simp [he]
  rw [h.coeff (by omega : l+1 < q)]

end J2.IntegralAxis
