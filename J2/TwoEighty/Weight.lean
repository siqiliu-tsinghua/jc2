module

public import J2.Sixfold.Frame
public import J2.Cover.Grid
public import J2.Residue.RationalSharp
public import J2.Residue.ReadZoom
public import J2.Residue.CarryQuadratic
public import J2.Poles.EqualityCap

/-! # A quadratic moment on the double cover of the 42/14 corner -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open MvPolynomial Cover Residue Sixfold

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}

/-- A conic with the first two prescribed coefficients at a nonzero center. -/
def conic (a t u : K) :=
  (y K-C t*x K)^2-C (a^2)-C (2*a*u)*x K^2

def weight (a t u b c : K) :=
  y K*(conic a t u*conic a b c)

theorem conic_bound (a t u : K) : Bound (dir 1 1) (conic a t u) 2 := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x _ _
  have hy : Bound (dir 1 1) (y K) 1 := bound_y _ _
  exact (((hy.sub (hx.C_mul _)).pow 2).sub ((bound_C _ _).mono (by decide))).sub
    ((hx.pow 2).C_mul _)

theorem weight_bound (a t u b c : K) : Bound (dir 1 1) (weight a t u b c) (↑(5:ℕ)) :=
  (bound_y _ _).mul ((conic_bound _ _ _).mul (conic_bound _ _ _))

theorem even_action (h : Congruent P 2 (k*14)) : Character 1 2 0 P := by
  have hg : Grid P 1 2 0 := by
    intro m hm
    have := h m hm
    unfold Nat.ModEq at this
    omega
  exact hg.character (by decide) (by decide) (by decide)

theorem odd_action (h : Congruent Q 2 (5*14)) (a t u b c : K) :
    Character 1 2 1 (weight a t u b c*Q) := by
  intro v hv
  have hn : v ≠ 0 := by intro hz; simp [hz] at hv
  have he := even_action h v hv
  simp only [dilate,pow_zero,pow_one,inv_one,map_one,one_mul] at he
  have hc (p q : K) : subst (C v*x K) (C v*y K) (conic a p q) = conic a p q := by
    simp only [conic,map_sub,map_pow,map_mul,subst_x,subst_y,subst_C]
    rw [show C v*y K-C p*(C v*x K) = C v*(y K-C p*x K) by ring,
      mul_pow,mul_pow,← map_pow,hv,map_one,one_mul,one_mul]
  simp only [dilate,pow_one,weight,map_mul,he,hc,subst_y]
  simp only [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

def extended (a t u b w p q : K) :=
  weight a t u b w + C p*x K^3*(y K^2-C (a^2)) + C q*x K^4*y K

theorem extended_bound (a t u b w p q : K) :
    Bound (dir 1 1) (extended a t u b w p q) (↑(5:ℕ)) := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x _ _
  have hy : Bound (dir 1 1) (y K) 1 := bound_y _ _
  exact ((weight_bound _ _ _ _ _).add (((hx.pow 3).C_mul _).mul
    ((hy.pow 2).sub ((bound_C _ _).mono (by decide))))).add (((hx.pow 4).C_mul _).mul hy)

theorem extended_action (h : Congruent Q 2 (5*14)) (a t u b w p q : K) :
    Character 1 2 1 (extended a t u b w p q*Q) := by
  intro v hv
  have hn : v ≠ 0 := by intro hz; simp [hz] at hv
  have he := even_action h v hv
  have hw := odd_action h a t u b w v hv
  simp only [dilate,pow_zero,pow_one,inv_one,map_one,one_mul] at he hw ⊢
  rw [extended,add_mul,add_mul,map_add,map_add,mul_add,mul_add,hw]
  have hv' : (C v : Plane K)^2 = 1 := by rw [← map_pow,hv,map_one]
  have h₃ : (C v : Plane K)^3 = C v := by rw [pow_succ,hv',one_mul]
  have h₄ : (C v : Plane K)^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,hv',one_pow]
  simp only [map_mul,map_sub,map_pow,subst_C,subst_x,subst_y,he,mul_pow,h₃,h₄,hv',one_mul]
  simp only [← mul_assoc,← map_mul]
  simp [mul_assoc, mul_left_comm,mul_comm, hn]
  left
  rw [← map_mul, mul_inv_cancel₀ hn, map_one, mul_one]

theorem origin (hp : Regular P 4 c d) (hq : Regular Q 5 c d) (a t u b w p q : K)
    (h : Value P (extended a t u b w p q*Q) (4*2) 200 22 v) : v = 0 := by
  have hh := (h.shift (by decide) (by decide : 0 < 3) c).shift
    (by decide) (by decide : 0 < 5) d
  have he (A : Plane K) :
      subst (x K) (shiftY 5 d) (subst (x K) (shiftY 3 c) A) = adjust c d A := by
    simp only [shiftY,adjust,subst_subst,map_add,map_pow,map_mul,subst_x,subst_y,subst_C]
    congr 2
    ring
  rw [he,he,map_mul] at hh
  have hy : x K^3 ∣ zoom 7 1 (adjust c d (y K)) := by
    refine ⟨x K^4*y K+C c+C d*x K^2,?_⟩
    simp only [adjust,zoom,subst_y,subst_x,map_add,map_pow,map_mul,subst_C,pow_one]
    ring
  have hq' : x K^70 ∣ zoom 7 1 (adjust c d Q) := by
    rw [zoom_eq (a := 7) (b := 1) hq]
    exact dvd_mul_right _ _
  have hw : x K^3 ∣ zoom 7 1 (adjust c d (extended a t u b w p q)) := by
    have hx : zoom 7 1 (adjust c d (x K)) = x K := by simp [zoom,adjust]
    simp only [extended,weight,map_add,map_mul,map_pow,hx]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hy _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) (dvd_mul_of_dvd_right hy _)
  have hd : x K^73 ∣ zoom 7 1 (adjust c d (extended a t u b w p q)*adjust c d Q) := by
    rw [map_mul,show 73 = 3+70 from rfl,pow_add]
    exact mul_dvd_mul hw hq'
  by_contra hn
  have := hh.zoom_min hn (by decide) (by decide : 0 < 7) (by decide : 0 < 1) hp hd
    (by decide)
  omega

end J2.TwoEighty
