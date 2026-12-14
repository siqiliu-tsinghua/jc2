module

public import J2.TwoFiftyTwo.Spectrum.Top

/-! # Normalization at the two endpoints and the middle coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e J : K}
    {σ : ℕ → K} {i j : ℕ}

structure Normal (P Q : Plane K) (a c d e J : K) : Prop extends Pair P Q a c d e J where
  unit : entry P 0 5 = 1
  mid : entry P 1 3 = 1
  high : entry Q 0 12 = 1

theorem scaled_den (a c d e t : K) :
    subst (C t*x K) (C 1*y K) (den (t^3*a) (t^2*c) (t^2*d) (t*e)) =
      C (t^6)*den a c d e := by
  simp only [den,line,map_mul,map_pow,map_add,subst_C,subst_x,subst_y,map_one]
  ring

theorem Pair.scale (h : Pair P Q a c d e J)
    {t u v : K} (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Pair (dilate t 1 u P) (dilate t 1 v Q) (a/t^3) (c/t^2) (d/t^2) (e/t) (u*v*J*t^7) := by
  refine ⟨?_,mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) h.jn) (pow_ne_zero _ ht),
    div_ne_zero h.an (pow_ne_zero _ ht),h.p.dilate _ _ _,h.q.dilate _ _ _,
    h.left.dilate _ _ _,h.right.dilate _ _ _,?_,?_⟩
  · have he := scaled_den (a/t^3) (c/t^2) (d/t^2) (e/t) t
    rw [mul_div_cancel₀ _ (pow_ne_zero _ ht),mul_div_cancel₀ _ (pow_ne_zero _ ht),
      mul_div_cancel₀ _ (pow_ne_zero _ ht),mul_div_cancel₀ _ ht] at he
    rw [dilate,dilate,jac_C_mul_left,jac_C_mul_right,jac_subst,h.source,map_mul,
      subst_C,he,jac_C_mul_left,jac_C_mul_right,jac_x]
    simp only [y,pderiv_X_self,map_mul,map_pow,map_one]
    ring
  · simp [entry_dilate,hu,h.tip]
  · rw [entry_dilate,entry_dilate,h.slope]
    field_simp

theorem Pair.normalize [CharZero K] (h : Pair P Q a c d e J) :
    ∃ (U V : Plane K) (a c d e J : K), Normal U V a c d e J := by
  have hp := h.tip
  have hq := h.first
  have hm := h.middle
  refine ⟨_,_,_,_,_,_,_,h.scale (div_ne_zero hp hm) (inv_ne_zero hp) (inv_ne_zero hq),?_,?_,?_⟩
  · simp [entry_dilate,hp]
  · rw [entry_dilate]
    field_simp
  · simp [entry_dilate,hq]

def units : Book := [(slot 0 0 5,1,[(1,1)]),(slot 0 1 3,1,[(1,1)]),
  (slot 1 0 12,1,[(1,1)])]

theorem Normal.start (h : Normal P Q a c d e J) :
    Holds (inputs P Q a c d e J) units := by
  intro t ht
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  all_goals
    simp (disch := decide) [eval_form,Check.eval,value_one,read_p,read_q,h.unit,h.mid,h.high]

end J2.TwoFiftyTwo.Spectrum
