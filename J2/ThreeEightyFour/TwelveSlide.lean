module

public import J2.ThreeEightyFour.TwelveSharp
import J2.Approx.Nonzero
import J2.Twin.Rows

/-! # Translation along the first displacement of a triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {D R S : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem slide (P : Plane K) (hn : 0 < n) (a : K) :
    ∃ W : Plane K, subst (x K) (shiftY n a) P = P+x K^n*W ∧
      border W = C a * derivative (border P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨U,hu,hu'⟩ := hp
    obtain ⟨V,hv,hv'⟩ := hq
    exact ⟨U+V,by rw [map_add,hu,hv]; ring,by rw [map_add,hu',hv',map_add,map_add]; ring⟩
  | mul_X p j ih =>
    obtain ⟨U,hu,hu'⟩ := ih
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · change ∃ W, subst _ _ (p*x K) = _ ∧ _ = _ * derivative (border (p*x K))
      refine ⟨U*x K,?_,by simp⟩
      rw [map_mul,hu,subst_x]
      ring
    change ∃ W, subst _ _ (p*y K) = _ ∧ _ = _ * derivative (border (p*y K))
    refine ⟨U*y K + MvPolynomial.C a*(p+x K^n*U),?_,?_⟩
    · rw [map_mul,hu,subst_y,shiftY]
      ring
    · simp only [map_add,map_mul,map_pow,border_y,border_C,border_x,zero_pow hn.ne',hu',
        derivative_mul,derivative_X]
      ring

omit [CharZero K] [IsAlgClosed K] in
theorem slide_row (P : Plane K) (hn : 0 < n) (a : K) :
    coeffX (subst (x K) (shiftY n a) P) n =
      coeffX P n+C a*derivative (border P) := by
  obtain ⟨W,hw,hb⟩ := slide P hn a
  rw [hw,coeffX_add,coeffX_of_pad,hb]

omit [CharZero K] [IsAlgClosed K] in
theorem slide_gap (ho : OddGap P n) (hn : 0 < n) (z a : K) :
    OddGap (subst (x K) (shiftY n a) (center z P)) n := by
  obtain ⟨W,hw,_⟩ := slide (center z P) hn a
  intro i hi hi'
  rw [hw,coeffX_eq (P := center z P+x K^n*W) (Q := center z P)
    (show x K^n ∣ center z P+x K^n*W-center z P by simp) hi,coeffX_center,ho i hi hi',zero_comp]

omit [CharZero K] [IsAlgClosed K] in
theorem Flow.recenter (h : Flow n f D R) (z : K) :
    Flow n (f.comp (X+C z)) (D.comp (X+C z)) (R.comp (X+C z)) := by
  have he := congrArg (fun F : K[X] => F.comp (X+C z)) h
  simp only [sub_comp,mul_comp,natCast_comp,ofNat_comp,Nat.cast_ofNat,pow_comp] at he
  simpa only [Flow,derivative_comp,derivative_X_add_C,one_mul] using he

omit [CharZero K] [IsAlgClosed K] in
theorem Flow.localize (h : Flow n (X^3*L) D R) :
    ∃ S : K[X], C (6-n:K)*(D-C (R.eval 0)*derivative ((X^3*L)^2)) = X^6*S ∧
      S.eval 0 = (6*(6-n:K)-8)*L.eval 0^2*(derivative R).eval 0 := by
  have ht : X ∣ R-C (R.eval 0) := X_dvd_iff.mpr (by simp [coeff_zero_eq_eval_zero])
  obtain ⟨W,hw⟩ := ht
  have hr : W.eval 0 = (derivative R).eval 0 := by
    rw [sub_eq_iff_eq_add.mp hw]
    simp [derivative_mul]
  refine ⟨2*(6-n:K[X])*L*(3*L+X*derivative L)*W-8*L^2*derivative R,?_,?_⟩
  · unfold Flow at h
    rw [map_sub,map_ofNat,map_natCast,mul_sub,h,derivative_pow,derivative_mul,derivative_pow,
      derivative_X]
    norm_num [map_ofNat]
    linear_combination 2*(6-n:K[X])*X^5*L*(3*L+X*derivative L)*hw
  · simp only [eval_sub,eval_ofNat,eval_natCast,eval_mul,eval_pow,eval_add,eval_X,hr]
    ring

omit [CharZero K] [IsAlgClosed K] in
theorem Flow.triple (h : Flow n f (coeffX P n) R) (hp : border P = f^2)
    (hf : f = (X-C z)^3*L) (hn : 0 < n) :
    ∃ S : K[X], C (6-n:K)*coeffX
      (subst (x K) (shiftY n (-R.eval z)) (center z P)) n = X^6*S ∧
      S.eval 0 = (6*(6-n:K)-8)*amplitude f 3 z^2*(derivative R).eval z := by
  have he : f.comp (X+C z) = X^3*L.comp (X+C z) := by
    rw [hf,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have ht := h.recenter z
  rw [he] at ht
  obtain ⟨S,hs,hv⟩ := ht.localize
  refine ⟨S,?_,?_⟩
  · rw [slide_row _ hn,coeffX_center,border_center,hp,pow_comp,he,map_neg,neg_mul,← sub_eq_add_neg]
    simpa only [eval_comp,eval_add,eval_X,eval_C,zero_add] using hs
  · rw [amplitude_factor hf,hv,derivative_comp,derivative_X_add_C,one_mul,eval_comp,eval_comp,
      eval_add,eval_X,eval_C,zero_add]

omit [IsAlgClosed K] in
theorem six_unit (hn : n%2 = 1) : (6-n:K) ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (show 6 ≠ n by omega)

omit [IsAlgClosed K] in
theorem read_slide (h : C (6-n:K)*coeffX P n = X^6*S) (hn : n%2 = 1) :
    (∀ j, j < 6 → entry P n j = 0) ∧ (6-n:K)*entry P n 6 = S.eval 0 := by
  constructor
  · intro j hj
    have ht := congrArg (fun A : K[X] => A.coeff j) h
    rw [coeff_C_mul,coeffX_coeff,coeff_X_pow_mul',ite_eq_right (by omega)] at ht
    exact (mul_eq_zero.mp ht).resolve_left (six_unit hn)
  have ht := congrArg (fun A : K[X] => A.coeff 6) h
  rw [coeff_C_mul,coeffX_coeff,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero] at ht
  exact ht

end J2.ThreeEightyFour.Twelve
