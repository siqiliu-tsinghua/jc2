module

public import J2.Physical.Transform

/-! # The cubic root coefficients in the two physical coordinates -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g u v w A B D E : Polynomial K} {a b d z J c : K} {m n r k i j : ℕ}

/-- u, v/f, w/f² are the odd, even, odd corrections in the square
variable, after removing one factor of the unsquared variable for each odd row. -/
def Root (P : Plane K) (f u v w : K[X]) : Prop :=
  Four P (expand K 2 f^3)
    (3*(expand K 2 f)^2*(X*expand K 2 u))
    (3*expand K 2 f*((X*expand K 2 u)^2+expand K 2 v))
    ((X*expand K 2 u)^3+6*(X*expand K 2 u)*expand K 2 v+3*X*expand K 2 w)

def lin (c : K) (f u : K[X]) := X*u+2*C c*f

def quad (c : K) (f u v : K[X]) := X*(v+C c*f*u+C c^2*f*derivative f)

def tail (c : K) (f u w : K[X]) := w+C c^2*f^2*derivative u

def Roots (R : Plane K) (A B D E : K[X]) : Prop :=
  Four R (A^3) (3*A^2*B) (3*A*(B^2+D)) (B^3+6*B*D+3*E)

set_option maxHeartbeats 1500000 in
theorem read (p : Root P f u v w) (he : middle c R = shiftY 1 c^6*P) :
    Roots R (X*f) (lin c f u) (quad c f u v) (X^2*tail c f u w) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (mid_rows R c).same ((Four.sixth c).mul p) he
  have a : border R = (X*f)^3 := by
    apply expand_injective (by decide : 0 < 2)
    rw [h₀,map_pow,map_mul,expand_X]
    ring
  have b : coeffX R 1 = 3*(X*f)^2*lin c f u := by
    apply expand_injective (by decide : 0 < 2)
    apply mul_left_cancel₀ X_ne_zero
    rw [h₁,lin]
    simp only [map_mul,map_add,map_pow,expand_X,map_ofNat,expand_C]; ring
  have d : coeffX R 2 = 3*(X*f)*(lin c f u^2+quad c f u v) := by
    rw [a,b] at h₂
    apply expand_injective (by decide : 0 < 2)
    apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
    simp only [lin,quad,derivative_pow,derivative_mul,derivative_X,map_mul,map_add,map_pow,
      expand_X,map_ofNat,map_natCast,map_one,expand_C] at h₂ ⊢
    push_cast at h₂
    linear_combination h₂
  refine ⟨a,b,d,?_⟩
  rw [b,d] at h₃
  apply expand_injective (by decide : 0 < 2)
  apply mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero)
  simp only [lin,quad,tail,derivative_pow,derivative_mul,derivative_C,derivative_ofNat,
    derivative_X,map_mul,map_add,map_pow,expand_X,map_ofNat,map_natCast,expand_C] at h₃ ⊢
  norm_num [map_ofNat] at h₃
  linear_combination h₃

def dispersion (c : K) (f u v : K[X]) :=
  4*X*v-X^2*u^2+4*C c^2*f*(X*derivative f-f)

theorem Roots.quadratic (h : Roots R (X*f) (lin c f u) (quad c f u v) E) :
    second (coeffX R 0) (coeffX R 1) (coeffX R 2) = 9*((X*f)^4*dispersion c f u v) := by
  unfold Roots at h
  rw [second,coeffX_zero,h.zero,h.one,h.two,lin,quad,dispersion]
  ring

theorem Roots.cubic (h : Roots R A B D E) :
    third (coeffX R 0) (coeffX R 1) (coeffX R 2) (coeffX R 3) = 81*(A^6*E) := by
  unfold Roots at h
  rw [third,coeffX_zero,h.zero,h.one,h.two,h.three]
  ring

theorem Root.bounds [CharZero K] (p : Root P f u v w) (hf : f.natDegree = 7)
    (he : middle c R = shiftY 1 c^6*P)
    (h₂ : (second (coeffX R 0) (coeffX R 1) (coeffX R 2)).natDegree ≤ 40)
    (h₃ : (third (coeffX R 0) (coeffX R 1) (coeffX R 2) (coeffX R 3)).natDegree ≤ 60) :
    (dispersion c f u v).natDegree ≤ 8 ∧ (tail c f u w).natDegree ≤ 10 := by
  have h := read p he
  have hn := mul_ne_zero X_ne_zero (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega))
  have hd : (X*f).natDegree = 8 := by
    rw [natDegree_mul X_ne_zero (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)),natDegree_X,hf]
  constructor
  · by_cases hv : dispersion c f u v = 0
    · simp [hv]
    rw [h.quadratic,← map_ofNat C,natDegree_C_mul (by norm_num),
      natDegree_mul (pow_ne_zero _ hn) hv,natDegree_pow,hd] at h₂
    omega
  by_cases hw : tail c f u w = 0
  · simp [hw]
  rw [h.cubic,← map_ofNat C,natDegree_C_mul (by norm_num),
    natDegree_mul (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ X_ne_zero) hw),
    natDegree_pow,hd,natDegree_mul (pow_ne_zero _ X_ne_zero) hw,natDegree_X_pow] at h₃
  omega

end J2.Physical
