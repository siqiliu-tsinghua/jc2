module

public import J2.TwoSeven.Interpolate
public import J2.TwoRoots.Denominator
public import J2.TwoRoots.Estimate

/-! # A common rational change of variables at three places -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open TwoRoots Polynomial

variable {K : Type*} [Field K] {t : K} {B q R : Polynomial K}

def line (K : Type*) [Field K] : Plane K := x K - 1
abbrev u (K : Type*) [Field K] := embed K (x K)
abbrev L (K : Type*) [Field K] := embed K (line K)
def first (t : K) := base K t*u K/L K
def small (t : K) := L K/(base K t*u K)
def num (B : Polynomial K) : Plane K := along B + line K^7*y K
def second (B : Polynomial K) := embed K (num B) / u K^4
def pull (t : K) (B : Polynomial K) (e : ℕ) (P : Plane K) :=
  u K^(4*e) * atPair (base K) (first t) (second B) P

theorem line_border (K : Type*) [Field K] : border (line K) = -1 := by simp [line]

theorem L_ne (K : Type*) [Field K] : L K ≠ 0 := by
  apply (map_ne_zero_iff _ (inj K)).mpr
  intro h
  have he := line_border K
  rw [h,map_zero] at he
  exact neg_ne_zero.mpr one_ne_zero he.symm

theorem small_ne (ht : t ≠ 0) : small t ≠ 0 :=
  div_ne_zero (L_ne K) (mul_ne_zero ((map_ne_zero_iff _ (base K).injective).mpr ht) (sx_ne K))

theorem small_clears (t : K) : Clears (x K) (small t) := by
  refine ⟨1, line K * MvPolynomial.C t⁻¹,?_⟩
  have hx := sx_ne K
  rw [pow_one,map_mul,show embed K (MvPolynomial.C t⁻¹) = base K t⁻¹ from rfl,map_inv₀,
    small,div_eq_mul_inv,mul_inv]
  unfold u L
  rw [← mul_assoc,← mul_assoc]
  field_simp

theorem expansion (ht : t ≠ 0)
    (hr : X*R = C t⁻¹*((X-1)-(X-1)^7)) (q : Polynomial K) (v : RatPlane K) :
    ∃ f : RatPlane K, Clears (x K) f ∧
      atPair (base K) (small t) v (along q) = embed K (along (q.comp R)) + L K^7*f := by
  have hd : small t = embed K (along R) + L K^7*(base K t⁻¹/u K) := by
    have he := congrArg (fun A => embed K (along A)) hr
    simp only [map_mul,along_X,map_sub,map_one,along_C,map_pow] at he
    change u K*embed K (along R) = base K t⁻¹*((u K-1)-(u K-1)^7) at he
    rw [map_inv₀] at he ⊢
    have hx : u K ≠ 0 := sx_ne K
    have hn : base K t ≠ 0 := (map_ne_zero_iff _ (base K).injective).mpr ht
    rw [small,show L K = u K-1 by simp [L,u,line]]
    field_simp at he ⊢
    linear_combination -he
  induction q using Polynomial.induction_on with
  | C c =>
    refine ⟨embed K 0,Clears.of_poly _ _,?_⟩
    simp [base]
  | add p q hp hq =>
    obtain ⟨f,hf,he⟩ := hp
    obtain ⟨g,hg,hu⟩ := hq
    refine ⟨f+g,hf.add hg,?_⟩
    rw [map_add,map_add,add_comp,map_add,map_add,he,hu]
    ring
  | monomial n c ih =>
    obtain ⟨f,hf,he⟩ := ih
    have hw : Clears (x K) (base K t⁻¹/u K) := by
      simpa only [pow_one,base,u,RingHom.comp_apply] using (Clears.of_poly (x K) (MvPolynomial.C t⁻¹)).div (sx_ne K) 1
    refine ⟨_,(hf.mul (small_clears t)).add ((Clears.of_poly _ (along ((C c * X^n).comp R))).mul hw),?_⟩
    rw [pow_succ,← mul_assoc,map_mul,map_mul,he,along_X,at_x,mul_comp _ X,X_comp,map_mul,map_mul,hd]
    ring

def Matches (t : K) (B q : Polynomial K) :=
  ∃ h : RatPlane K, Clears (x K) h ∧ second B =
    atPair (base K) (small t) 0 (along q) + small t^7*h

theorem matching (ht : t ≠ 0) (q : Polynomial K) (a b : K) :
    ∃ B : Polynomial K, B.eval 0 = b ∧ (B-C a*X^8).natDegree ≤ 7 ∧ Matches t B q := by
  obtain ⟨R,hR⟩ := reciprocal t
  obtain ⟨B,hb,ha,A,hA⟩ := interpolate (X^4*q.comp R) a b
  obtain ⟨f,hf,he⟩ := expansion ht hR q 0
  let g := embed K (along A+y K)/u K^4
  have hg : Clears (x K) g := (Clears.of_poly _ _).div (sx_ne K) _
  have hu : Clears (x K) ((base K t*u K)^7) := by
    change Clears _ ((embed K (MvPolynomial.C t)*embed K (x K))^7)
    rw [← map_mul,← map_pow]; exact Clears.of_poly _ _
  have hf' : Clears (x K) (-f) := by simpa using (Clears.of_poly (x K) (-1)).mul hf
  refine ⟨B,hb,ha,(base K t*u K)^7*(g+ -f),hu.mul (hg.add hf'),?_⟩
  have hx : u K ≠ 0 := sx_ne K
  have hn : base K t ≠ 0 := (map_ne_zero_iff _ (base K).injective).mpr ht
  have hh : second B = embed K (along (q.comp R))+L K^7*g := by
    have hz : num B = x K^4*along (q.comp R) + line K^7*(along A+y K) := by
      have hc := congrArg along hA
      rw [map_sub,map_mul,map_pow,along_X,map_mul,map_pow,map_sub,along_X,map_one] at hc
      unfold num line
      linear_combination hc
    rw [second,hz,map_add,map_mul,map_mul,map_pow,map_pow]
    change (u K^4* _+L K^7*_) / u K^4 = _
    unfold g
    field_simp
  rw [hh,he,small,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hn hx))]
  ring

theorem at_along (v w : RatPlane K) (q : Polynomial K) :
    atPair (base K) v w (along q) = atPair (base K) v 0 (along q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n c => simp [← C_mul_X_pow_eq_monomial]

theorem Matches.clears (hm : Matches t B q) (ht : t ≠ 0) {n : ℕ} {P : Plane K}
    (hp : Bound (dir 1 1) P n)
    (hd : Light.Deep 8 n (translateY (X*q) (atInfinity n P))) (e : ℕ) :
    Clears (x K) (pull t B e P) := by
  obtain ⟨h,hh,he⟩ := hm
  have hs := small_ne ht
  change Bound (inward 8 1) _ (-(n:ℤ)) at hd
  have hc := (small_clears t).subst hh
    (reindex (inward 8 1) (-(n:ℤ)) 1 (translateY (X*q) (atInfinity n P)))
  have hr : small t ^ (8:ℤ)*h + small t * atPair (base K) (small t) (small t ^ (8:ℤ)*h) (along q) =
      small t * second B := by
    rw [at_along,he]
    norm_num
    ring
  have hu : (small t)⁻¹ = first t := by rw [small,first,inv_div]
  rw [at_reindex hd _ hs,inward,dir_zero,dir_one,neg_neg,neg_neg,zpow_one,translateY,
    at_subst,at_x,map_add,at_y,map_mul,map_mul,along_X,at_x,hr,atInfinity,
    at_reindex hp _ hs,dir_zero,dir_one,zpow_neg_one,inv_mul_cancel_left₀ hs,
    hu,zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ hs)] at hc
  have h' := (Clears.of_poly (x K) (x K^(4*e))).mul hc
  rw [map_pow] at h'
  exact h'

end J2.TwoSeven
