module

public import J2.TwoSeven.Bounds
public import J2.TwoRoots.Differential

/-! # The Jacobian source of the joint chart -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open MvPolynomial TwoRoots

variable {K : Type*} [Field K] {P Q U V : Plane K} {t J : K} {B : Polynomial K}

theorem first_x (t : K) : Differential 0 (first t) (-base K t/L K^2) := by
  refine ⟨C t*x K,line K,L_ne K,?_,?_⟩
  · rw [first,mul_div_cancel₀ _ (L_ne K),map_mul]; rfl
  · rw [pderiv_C_mul,show pderiv 0 (x K) = 1 by simp [x],mul_one,
      show pderiv 0 (line K) = 1 by simp [line,x],map_one,one_mul,first]
    change base K t = _+L K*_
    have hl := L_ne K
    field_simp
    rw [show L K = u K-1 by simp [L,u,line]]
    ring

theorem first_y (t : K) : Differential 1 (first t) 0 := by
  refine ⟨C t*x K,line K,L_ne K,?_,?_⟩
  · rw [first,mul_div_cancel₀ _ (L_ne K),map_mul]; rfl
  · simp [line,x]

theorem second_y (B : Polynomial K) : Differential 1 (second B) (L K^7/u K^4) := by
  have hx : u K ≠ 0 := sx_ne K
  refine ⟨num B,x K^4,by rw [map_pow]; exact pow_ne_zero _ hx,?_,?_⟩
  · rw [map_pow,second,mul_div_cancel₀ _ (pow_ne_zero _ hx)]
  · have hh : pderiv 1 (num B) = line K^7 := by simp [num,along_dy,line,x,y]
    rw [hh,show pderiv 1 (x K^4) = 0 by simp [x],map_zero,zero_mul,zero_add,
      map_pow,map_pow,mul_div_cancel₀ _ (pow_ne_zero _ hx)]

theorem source (hp : embed K U = pull t B 2 P) (hq : embed K V = pull t B 3 Q)
    (he : jac P Q = C J) :
    localJac 8 12 U V = C (t*J)*x K^17*line K^5 := by
  have hx : u K ≠ 0 := sx_ne K
  have hl := L_ne K
  have hz : ∃ a : RatPlane K, Differential 0 (second B) a := by
    unfold second u
    rw [← map_pow]
    exact Differential.exists_div _ _ (by rw [map_pow]; exact pow_ne_zero _ hx)
  obtain ⟨a,ha⟩ := hz
  have h := (first_x t).bracket ha (first_y t) (second_y B) (n := 8) (m := 12) hp hq
  rw [he,at_C,zero_mul,sub_zero] at h
  apply inj K
  change embed K (localJac (↑(8:ℕ)) (↑(12:ℕ)) U V) = _
  rw [h,map_mul,map_mul,map_pow,map_pow,show embed K (C (t*J)) = base K (t*J) from rfl,map_mul]
  change -u K^(8+12+1:ℕ) * (-base K t/L K^2 * (L K^7/u K^4)) * base K J =
    base K t*base K J*u K^17*L K^5
  field_simp
  ring

structure Strip (P : Plane K) (e : ℕ) (h : K) : Prop where
  low : Bound (inward 1 2) P (-↑(7*e:ℕ))
  high : Bound (dir 2 1) P (↑(9*e:ℕ))
  total : Bound (dir 1 1) P (↑(8*e:ℕ))
  initial : border P = (Polynomial.X^7*(1+Polynomial.C h*Polynomial.X))^e

structure Joint (U V : Plane K) (h J : K) : Prop where
  nz : h ≠ 0
  jn : J ≠ 0
  left : Strip U 2 h
  right : Strip V 3 h
  equation : localJac 8 12 U V = C J*x K^17*line K^5

theorem strip {z w a b c d : K} {e : ℕ} (ht : t ≠ 0)
    (h : EndData P e z b) (g : EndData (translateX t P) e w c)
    (hz : t^4*B.eval 0 = z) (hb : (B-Polynomial.C a*Polynomial.X^8).natDegree ≤ 7)
    (hw : t^4*a = w) (he : embed K U = pull t B e P) (hd : d ≠ 0)
    (hi : border U = Polynomial.C d * (Polynomial.X^7*(1+Polynomial.C (t^4/b)*Polynomial.X))^e) :
    Strip (C d⁻¹*U) e (t^4/b) := by
  obtain ⟨h₁,h₂⟩ := g.upper ht hb hw he
  refine ⟨(h.low ht hz he).C_mul _,h₂.C_mul _,h₁.C_mul _,?_⟩
  rw [map_mul,border_C,hi,← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]

theorem joint [CharZero K] [IsAlgClosed K] {T H : Plane K} {z : K}
    (g : Both P Q T t) (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7) :
    ∃ (U V : Plane K) (d J : K), Joint U V d J := by
  obtain ⟨p,hp,hq⟩ := regular g h
  obtain ⟨q,rfl⟩ := origin g.h.left hp
  obtain ⟨b,hb,h₁,h₂⟩ := at_end h
  obtain ⟨H',w,h'⟩ := g.other
  obtain ⟨c,_,g₁,g₂⟩ := at_end h'
  have hn := pow_ne_zero 4 g.nz
  obtain ⟨B,hz,hd,hm⟩ := matching g.nz q (w^4/t^4) (z^4/t^4)
  have h₀ : t^4*B.eval 0 = z^4 := by rw [hz,mul_div_cancel₀ _ hn]
  have hw := mul_div_cancel₀ (w^4) hn
  obtain ⟨U,a,hu,ha,hU⟩ := h₁.glue g.nz hb h₀
    (hm.clears g.nz (total_bound h.degrees.left) hp 2)
  obtain ⟨V,d,hv,hD,hV⟩ := h₂.glue g.nz hb h₀
    (hm.clears g.nz (total_bound h.degrees.right) hq 3)
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  refine ⟨_,_,_,(a⁻¹*d⁻¹)*(t*J),div_ne_zero hn hb,
    mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hD)) (mul_ne_zero g.nz hJ),
    strip g.nz h₁ g₁ h₀ hd hw hu ha hU,strip g.nz h₂ g₂ h₀ hd hw hv hD hV,?_⟩
  rw [localJac_scale,source hu hv hj,← mul_assoc,← mul_assoc,← map_mul]

end J2.TwoSeven
