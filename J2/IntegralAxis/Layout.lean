module

public import J2.IntegralAxis.Transport

/-! # An affine differential equation for the transported cubic coefficient -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

def linearTerm (v w : K) := C v*X+C w
def squareTerm (a b c : K) := C a*X^2+C b*X+C c

structure Layout (k : ℕ) (s u j v w a b c d : K) (A B H M : Polynomial K) : Prop where
  hk : 0 < k
  degA : A.natDegree = 3*k
  degB : B.natDegree = 4*k
  degH : H.natDegree < 3*k
  degM : M.natDegree < 3*k
  angle : br 3 4 A B = C j
  jn : j ≠ 0
  nonzero : v ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0
  second : (3*A*H-flow k 3 s u A^2).natDegree ≤ 4*k
  third : (27*A^2*M-9*A*flow k 3 s u A*H+2*flow k 3 s u A^3).natDegree ≤ 6*k
  response : 4*triple k 1 s u (flow k 3 s u A) H M =
    3*A*linearTerm v w-br 3 4 A (squareTerm a b c)-C d

variable [CharZero K]

theorem response (ha : A.natDegree = 3*k) (hb : B.natDegree = 4*k)
    (he : br 3 4 A B = C j) (hj : j ≠ 0) (hf : F.natDegree < 3*k)
    (hv : variation 3 A B F G = C v*X+C t) :
    ∃ (w a b c d : K), 4*F = 3*A*linearTerm (v/j) w-br 3 4 A (squareTerm a b c)-C d := by
  have hk : 0 < k := by omega
  have hl : C v*X+C t = C j*linearTerm (v/j) (t/j) := by
    rw [linearTerm,mul_add,← mul_assoc,← map_mul,← map_mul,mul_div_cancel₀ _ hj,mul_div_cancel₀ _ hj]
  obtain ⟨W,h₁,_⟩ := cramer (m := 4) (by decide : 3 ≤ 3) rfl hj he (hv.trans hl)
  have hd : (linearTerm (v/j) (t/j)).natDegree ≤ 1 := by unfold linearTerm; compute_degree!
  obtain ⟨r,T,ht,rfl⟩ := reduce_wedge ha hk (by decide) hf hd hb (by simp [he]) h₁
  have ht' : T = squareTerm (T.coeff 2) (T.coeff 1) (T.coeff 0) := by
    conv_lhs => rw [T.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp only [squareTerm,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    ring
  refine ⟨t/j,T.coeff 2,T.coeff 1,T.coeff 0,r*j,?_⟩
  rw [← ht',map_mul,← he]
  rw [Nat.cast_ofNat] at h₁
  rw [h₁]
  simp only [br,map_add,derivative_C_mul]
  ring

def HasLayout (K : Type*) [Field K] (k : ℕ) : Prop :=
  ∃ (s u j v w a b c d : K) (A B H M : Polynomial K), Layout k s u j v w a b c d A B H M

theorem Model.layout_of_rows (hm : Model p k P Q R J) (hj : j ≠ 0)
    (hr : Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3) (coeffX P 1)
      (coeffX Q 2) (coeffX P 0) (coeffX Q 1) j h (C w*X+C a) (C v*X+C b))
    (hn : (w = 0 ∧ v ≠ 0) ∨ coeffX P 2 ≠ 0) : HasLayout K k := by
  have ha := hm.first.degree
  have hb := hm.second.degree
  have hf := hm.first.low 2 (by decide)
  have hh := hm.first.low 1 (by decide)
  have ht := hm.first.low 0 (by decide)
  obtain ⟨s,u,r,_,he,hg⟩ := hr.flow_first hj ha hf
  rw [he,hg] at hr
  obtain ⟨t,hl⟩ := force_affine k s u h v w a b
  have hd := triple_low (k := k) (i := 1) s u (he ▸ hf) hh ht
  obtain ⟨l,e,f,g,d,hw⟩ := response ha hb hr.angle hj hd (hr.shear.transport.trans hl)
  refine ⟨s,u,j,_,l,e,f,g,d,_,_,_,_,by omega,ha,hb,hh,ht,hr.angle,hj,?_,?_,?_,hw⟩
  · rcases hn with ⟨rfl,hv⟩|hF
    · left
      simp only [mul_zero,sub_zero]
      exact div_ne_zero (mul_ne_zero (by norm_num) hv) hj
    right
    by_contra! hz
    apply hF
    rw [he,hz.1,hz.2]
    simp [flow]
  · rw [← he]; exact hm.centered.second
  rw [← he]; exact hm.centered.third

theorem Model.four_layout (hm : Model 3 4 P Q R J) : HasLayout K 4 := by
  obtain ⟨j,h,v,w,t,hj,hv,hr⟩ := hm.four_rows
  exact hm.layout_of_rows hj (w := 0) (a := w) (by simpa using hr) (.inl ⟨rfl,hv⟩)

theorem Model.five_layout (hm : Model 2 5 P Q R J) : HasLayout K 5 := by
  obtain ⟨_,_,_,_,_,hc,hr,_⟩ := hm.five_rows
  exact hm.layout_of_rows (mul_ne_zero hm.jn (pow_ne_zero _ hc)) hr (.inr hm.five_nonzero)

end J2.IntegralAxis
