module

public import J2.GD.Triples.Affine

/-! # An obstruction symmetric in the two equal residue marks -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

/-- The resultant obstruction to three fifth roots summing to zero. -/
def test {K : Type*} [CommRing K] (p q r : K) : K :=
  (p+q+r)^5 + 3125*(p*q*r)*(p*q+q*r+r*p) - 625*(p*q*r)*(p+q+r)^2

def weight {K : Type*} [CommRing K] (d x y z : K) : K :=
  (x^2+d)^2*(y-z)^4

def obstruction {K : Type*} [CommRing K] (d x y z m : K) : K :=
  test (weight d x y z) (weight d y z x) (m*weight d z x y)

def zeroAt {K : Type*} [CommRing K] (a b c d x : K) : K :=
  x^3+(a-1)*x^2+b*x+(c-d)

def ratio {K : Type*} [CommRing K] (m : K) : K := (m-1)*(m^2-10*m+1)

variable {K : Type*} [Field K] {a b c d x y z v w u J m s t : K}

theorem test_zero (hs : v+w+u = 0) : test (v^5) (w^5) (u^5) = 0 := by
  have he : u = -v-w := by linear_combination hs
  have h₁ : v^5+w^5+u^5 = -5*(v*w+w*u+u*v)*(v*w*u) := by rw [he]; ring
  have h₂ : v^5*w^5+w^5*u^5+u^5*v^5 = (v*w+w*u+u*v)^5 + 5*(v*w+w*u+u*v)^2*(v*w*u)^2 := by
    rw [he]; ring
  rw [test,h₁,h₂,← mul_pow,← mul_pow]
  generalize v*w*u = l
  generalize v*w+w*u+u*v = r
  ring

theorem test_scale (p q r g : K) : test (g*p) (g*q) (g*r) = g^5*test p q r := by
  unfold test
  ring

theorem opposite [CharZero K] (hj : J ≠ 0) (h₁ : Mark J s) (h₂ : Mark J t)
    (he : s*(x^2+d)^2 = ((x-y)*(x-z))^4*v^5)
    (hf : s*(y^2+d)^2 = ((y-z)*(y-x))^4*w^5)
    (hg : t*(z^2+d)^2 = ((z-x)*(z-y))^4*u^5)
    (hs : v+w+u = 0) :
    ∃ m, ratio m = 0 ∧ obstruction d x y z m = 0 := by
  have hn := h₁.ne hj
  refine ⟨t/s,?_,?_⟩
  · unfold ratio
    rcases h₁.cases h₂ with h|h
    · rw [h,div_self hn,sub_self,zero_mul]
    apply mul_eq_zero_of_right
    field_simp
    linear_combination h
  let g := ((x-y)*(y-z)*(z-x))^4
  have h₃ : s*weight d x y z = g*v^5 := by
    unfold weight g
    linear_combination (y-z)^4*he
  have h₄ : s*weight d y z x = g*w^5 := by
    unfold weight g
    linear_combination (z-x)^4*hf
  have h₅ : s*(t/s*weight d z x y) = g*u^5 := by
    rw [← mul_assoc,mul_div_cancel₀ _ hn]
    unfold weight g
    linear_combination (x-y)^4*hg
  apply mul_left_cancel₀ (pow_ne_zero 5 hn)
  rw [obstruction,← test_scale,h₃,h₄,h₅,test_scale,test_zero hs,mul_zero,mul_zero]

structure Witness (a b c d x y z m : K) : Prop extends Shape a b c d where
  sum : x+y+z+a = 1
  first : zeroAt a b c d x = 0
  secondRoot : zeroAt a b c d y = 0
  last : zeroAt a b c d z = 0
  branch : ratio m = 0
  vanishes : obstruction d x y z m = 0

def Cancel (K : Type*) [Field K] : Prop :=
  ∃ a b c d x y z m : K, Witness a b c d x y z m

theorem at_node (h : cubic (a-1) b (c-d) = (X-C x)*((X-C y)*(X-C z)))
    (hv : Law J (cubic (a-1) b (c-d)) (cubic a b c) x v) :
    zeroAt a b c d x = 0 ∧ ∃ s : K, Mark J s ∧
      s*(x^2+d)^2 = ((x-y)*(x-z))^4*v^5 := by
  have hx : zeroAt a b c d x = 0 := by
    have he := congrArg (eval x) h
    simpa [zeroAt,cubic] using he
  have he : eval x (cubic a b c) = x^2+d := by
    simp [cubic]
    unfold zeroAt at hx
    linear_combination hx
  rw [Law,he,h] at hv
  have ht : eval x (derivative ((X-C x)*((X-C y)*(X-C z)))) = (x-y)*(x-z) := by
    simp [derivative_mul]
  rw [ht] at hv
  exact ⟨hx,hv.2⟩

theorem cancel [CharZero K] (hs : Shape a b c d) (hj : J ≠ 0)
    (h : cubic (a-1) b (c-d) = (X-C x)*((X-C y)*(X-C z)))
    (hv : Law J (cubic (a-1) b (c-d)) (cubic a b c) x v)
    (hw : Law J (cubic (a-1) b (c-d)) (cubic a b c) y w)
    (hu : Law J (cubic (a-1) b (c-d)) (cubic a b c) z u) (he : v+w+u = 0) :
    Cancel K := by
  have ht : x+y+z+a = 1 := by
    have h₂ := congrArg (fun p => coeff p 2) h
    simp only [cubic_coeff,coeff_product,coeff_sub,coeff_X,coeff_C,
      Finset.sum_range_succ,Finset.sum_range_zero] at h₂
    norm_num at h₂
    linear_combination h₂
  obtain ⟨hx,p,hp,hv⟩ := at_node h hv
  obtain ⟨hy,q,hq,hw⟩ := at_node (x := y) (y := z) (z := x) (by rw [h]; ring) hw
  obtain ⟨hz,r,hr,hu⟩ := at_node (x := z) (y := x) (z := y) (by rw [h]; ring) hu
  rcases hp.two hq hr with rfl|rfl|rfl
  · obtain ⟨m,hm,h₀⟩ := opposite hj hp hr hv hw hu he
    exact ⟨_,_,_,_,_,_,_,_,hs,ht,hx,hy,hz,hm,h₀⟩
  · obtain ⟨m,hm,h₀⟩ := opposite hj hr hq hu hv hw (by linear_combination he)
    exact ⟨_,_,_,_,_,_,_,_,hs,by linear_combination ht,hz,hx,hy,hm,h₀⟩
  · obtain ⟨m,hm,h₀⟩ := opposite hj hq hp hw hu hv (by linear_combination he)
    exact ⟨_,_,_,_,_,_,_,_,hs,by linear_combination ht,hy,hz,hx,hm,h₀⟩

end J2.GD.Triples
