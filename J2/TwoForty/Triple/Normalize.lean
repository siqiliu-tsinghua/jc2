module

public import J2.TwoForty.Triple.Origin

/-! # Independent normalizations of the two outputs and the cubic weight -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {E F L U V : Plane K} {J u r s c d e : K}

theorem Physical.ne (h : Physical E F u J) : u ≠ 0 := by
  intro hz
  have hh := h.form.leadA
  rw [hz,zero_pow (by decide : 3 ≠ 0),← h.form.da,Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_eq_zero] at hh
  have := h.form.da
  rw [hh,Polynomial.natDegree_zero] at this
  contradiction

theorem Physical.normalize (h : Physical E F u J) :
    Physical (C (u⁻¹^3)*E) (C (u⁻¹^4)*F) 1 (u⁻¹^3*u⁻¹^4*J) := by
  have hu := h.ne
  have hx := pow_ne_zero 3 (inv_ne_zero hu)
  have hy := pow_ne_zero 4 (inv_ne_zero hu)
  have he : localJac 3 4 (C (u⁻¹^3)*E) (C (u⁻¹^4)*F) = C (u⁻¹^3*u⁻¹^4*J) := by
    rw [localJac_scale,h.equation,map_mul C _ J]
  refine ⟨mul_ne_zero (mul_ne_zero hx hy) h.jn,he,?_,(grid_C _ _ _).mul h.ge,
    (grid_C _ _ _).mul h.gf,h.left.C_mul _,h.right.C_mul _,?_⟩
  · refine ⟨by rw [map_mul border,border_C,Polynomial.natDegree_C_mul hx,h.form.da],
      by rw [map_mul border,border_C,Polynomial.natDegree_C_mul hy,h.form.db],?_,?_,?_,?_,?_⟩
    · rw [map_mul border,border_C,Polynomial.coeff_C_mul,h.form.leadA,← mul_pow,inv_mul_cancel₀ hu]
    · rw [map_mul border,border_C,Polynomial.coeff_C_mul,h.form.leadB,← mul_pow,inv_mul_cancel₀ hu]
    · intro j hj hn
      rw [map_mul border,border_C,Polynomial.coeff_C_mul,h.form.first j hj hn,mul_zero]
    · intro j hj hn
      rw [map_mul border,border_C,Polynomial.coeff_C_mul,h.form.second j hj hn,mul_zero]
    have hh := congrArg border he
    rw [border_localJac,border_C] at hh
    norm_num at hh ⊢
    linear_combination hh
  rw [entry_scale]
  exact mul_ne_zero hx h.extra

theorem Relations.scale (h : Relations E F L U V c d e)
    (a b q : K) (ha : a ≠ 0) (hq : q ≠ 0) :
    Relations (C a*E) (C b*F) (C q*L) (C (b*a⁻¹*q⁻¹)*U) (C (b^2*(a⁻¹)^2)*V)
      (q*b*a⁻¹*c) (q*b^2*(a⁻¹)^2*d) (q^2*b^2*(a⁻¹)^2*e) := by
  have hx : C a*C a⁻¹ = (1:Plane K) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have hy : C q*C q⁻¹ = (1:Plane K) := by rw [← map_mul,mul_inv_cancel₀ hq,map_one]
  constructor
  · convert h.first.C_mul (q*b) using 1
    simp only [map_mul]
    linear_combination -(C b*C q*L^2*U*E)*hy-(C b*C q*(C q*C q⁻¹*L^2*U+C c)*E)*hx
  convert h.second.C_mul (q^2*b^2) using 1
  simp only [map_mul,map_pow]
  linear_combination
    -(C q^2*C b^2*E^2*(L^2*V+C d*x K*L+C e)*(C a*C a⁻¹+1))*hx

theorem Sharp.scale (h : Sharp E F L V e) (a b q : K) (ha : a ≠ 0) :
    Sharp (C a*E) (C b*F) (C q*L) (C (b^2*(a⁻¹)^2)*V) (q^2*b^2*(a⁻¹)^2*e) := by
  have hx : Polynomial.C a*Polynomial.C a⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  let A := border E
  let B := border F
  let W := border L
  let T := border V
  have he : (Polynomial.C q*W)^2*(Polynomial.C b*B)^2-
      (Polynomial.C a*A)^2*((Polynomial.C q*W)^2*(Polynomial.C (b^2*(a⁻¹)^2)*T)+
        Polynomial.C (q^2*b^2*(a⁻¹)^2*e)) =
      Polynomial.C (q^2*b^2)*(W^2*B^2-A^2*(W^2*T+Polynomial.C e)) := by
    simp only [map_mul,map_pow]
    linear_combination -(Polynomial.C q^2*Polynomial.C b^2*A^2*(W^2*T+Polynomial.C e)*
      (Polynomial.C a*Polynomial.C a⁻¹+1))*hx
  simp only [Sharp,map_mul border,border_C]
  dsimp [A,B,W,T] at he
  rw [he,Polynomial.coeff_C_mul,h,mul_zero]

theorem Origin.normalize (h : Origin E F L U V u J c d e r s) :
    ∃ E F L U V, ∃ J c d e s : K, Origin E F L U V 1 J c d e 1 s := by
  have hr := h.rn
  have hs := h.rel.scale (u⁻¹^3) (u⁻¹^4) r⁻¹
    (pow_ne_zero _ (inv_ne_zero h.data.ne)) (inv_ne_zero hr)
  refine ⟨_,_,_,_,_,_,_,_,_,r⁻¹*s,h.data.normalize,hs,
    h.sharp.scale _ _ _ (pow_ne_zero _ (inv_ne_zero h.data.ne)),one_ne_zero,?_⟩
  have hd := dvd_mul_of_dvd_right h.approx (C r⁻¹)
  rwa [mul_sub,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hr,← mul_assoc,← map_mul] at hd

end J2.TwoForty.First
