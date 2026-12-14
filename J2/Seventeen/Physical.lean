module

public import J2.Seventeen.Primitive
public import J2.Seventeen.Proportions

/-! # Extracting the first physical row at zero and at infinity -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S : K[X]}

theorem Tail.physical (b : Tail H T) (hr : coeffX P 1 = X^31*firstOp T U)
    (hl : U.natDegree ≤ 2) : entry P 1 41 = -21*U.coeff 2 := by
  have h₁ : (GD.radial T).natDegree ≤ 4 := (radial_le T).trans_eq b.degree
  have h₂ : (GD.radial U).natDegree ≤ 2 := (radial_le U).trans hl
  have h₀ : (6*(T*GD.radial U)-GD.radial T*U-29*(T*U)).natDegree ≤ 6 := by
    have ht := b.degree.le
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · apply natDegree_mul_le.trans
        rw [natDegree_ofNat,zero_add]
        exact natDegree_mul_le.trans (Nat.add_le_add ht h₂)
      exact natDegree_mul_le.trans (Nat.add_le_add h₁ hl)
    apply natDegree_mul_le.trans
    rw [natDegree_ofNat,zero_add]
    exact natDegree_mul_le.trans (Nat.add_le_add ht hl)
  rw [← coeffX_coeff,hr,show 41 = (4+(4+2))+31 by rfl,coeff_X_pow_mul,firstOp,
    coeff_mul_add_eq_of_natDegree_le b.degree.le h₀,coeff_sub,coeff_sub,
    coeff_ofNat_mul,coeff_ofNat_mul,coeff_mul_add_eq_of_natDegree_le b.degree.le h₂,
    coeff_mul_add_eq_of_natDegree_le h₁ hl,coeff_mul_add_eq_of_natDegree_le b.degree.le hl,
    radial_coeff,radial_coeff,b.top]
  norm_num
  ring

theorem Tail.initial (b : Tail H T) (hr : coeffX P 1 = X^31*firstOp T U)
    (hb : T.coeff 1 = 0) :
    entry P 1 31 = -29*(H.coeff 17)^2*U.coeff 0 ∧
    entry P 1 33 = -17*(H.coeff 17)^2*U.coeff 2-60*H.coeff 17*T.coeff 2*U.coeff 0 := by
  rw [b.low,← coeffX_coeff,← coeffX_coeff,hr,
    show 31 = 0+31 by rfl,show 33 = 2+(0+31) by rfl,coeff_X_pow_mul,coeff_X_pow_mul]
  unfold firstOp
  constructor <;> norm_num [coeff_ofNat_mul,convolution,Finset.sum_range_succ,radial_coeff,hb,
    coeff_sub] <;> ring

theorem Site.inner (a : Site P Q f g s u J) :
    (border (ramify 34 P)).coeff 31 = u^2*f.coeff 1 := by
  have e := congrArg (fun W : K[X] => W.coeff (1*3)) a.term.small.eqn
  rw [coeff_reflect,revAt_le (by decide),coeff_C_mul,coeff_expand_mul (by decide)] at e
  exact e

theorem Site.row₁ (a : Site P Q f g s u J) :
    entry P 1 31 = u^2*f.coeff 1 := by
  have ht := row_entry (d := 34) (i := 0) (j := 31) (k := 1) a.p rfl
  rw [row,coeffX_zero] at ht
  exact ht.symm.trans a.inner

variable [CharZero K] {z v c : K}
    (h : Column 21 γ P Q R H J) (b : Tail H T) (a : Site P Q f g s (H.coeff 17) J)

include a in
theorem Site.high (hv : Flow (border (ramify 34 P)) (border (ramify 51 Q))
    (row 34 2 P) (row 51 2 Q) z v c) :
    entry P 0 36 = 32*v*(H.coeff 17)^2 ∧
    entry P 1 33 = 34*z*(H.coeff 17)^2+29*v*(H.coeff 17)^2*f.coeff 1 := by
  have h₁ := congrArg (fun F : K[X] => F.coeff 36) hv.first
  have h₂ := congrArg (fun F : K[X] => F.coeff 33) hv.first
  have he : (border (ramify 34 P)).coeff 37 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [a.term.da]; decide)
  have ht : (border (ramify 34 P)).coeff 34 = (H.coeff 17)^2 := a.term.leadA
  rw [coeff_ofNat_mul,row_entry (d := 34) (k := 0) (i := 2) (j := 36) a.p rfl] at h₁
  rw [coeff_ofNat_mul,row_entry (d := 34) (k := 1) (i := 2) (j := 33) a.p rfl] at h₂
  simp only [mul_assoc,mul_add,add_mul,coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_derivative] at h₁ h₂
  norm_num [a.inner,he,ht] at h₁ h₂
  constructor <;> apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  · linear_combination h₁
  linear_combination h₂

section
variable (w : Marked 21 P Q H J)

omit [CharZero K] in
include w b in
theorem Marked.zero_row (n : ℕ) : entry P 0 (n+34) = (T*T).coeff n := by
  rw [← coeffX_coeff,coeffX_zero,w.first,b.factor,mul_pow,← pow_mul,show 17*2 = 34 by rfl,
    coeff_X_pow_mul,sq]

include w b a in
theorem Marked.bend (hs : row 34 1 P = 0) (hv : Flow (border (ramify 34 P))
    (border (ramify 51 Q)) (row 34 2 P) (row 51 2 Q) z v c) :
    T.coeff 1 = 0 ∧ T.coeff 2 = 16*v*H.coeff 17 ∧ v ≠ 0 := by
  have h₁ := row_entry (d := 34) (k := 0) (i := 1) (j := 1+34) a.p rfl
  have h₂ := (a.high hv).1
  rw [hs,coeff_zero,w.zero_row b 1] at h₁
  rw [show 36 = 2+34 by rfl,w.zero_row b 2,b.low] at h₂
  norm_num [convolution,Finset.sum_range_succ] at h₁ h₂
  have he : T.coeff 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
    linear_combination -h₁
  have he' : T.coeff 2 = 16*v*H.coeff 17 := by
    rw [b.low]
    rw [he] at h₂
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
    linear_combination h₂
  obtain ⟨S,e⟩ := w.clock
  exact ⟨he,he',fun hz => b.bend e w.degree he (by rw [he',hz]; ring)⟩

include w a in
theorem Marked.exclude_zero {M : ℕ → ℕ → K} (t : Values P Q M)
    (hs : M 7 2 = 0) (hr : M 7 1 = 0) (hd : M 8 4 = 0) : False := by
  obtain ⟨z,v,c,hv,h₁,h₂⟩ := t.corrected a hs hr (d := 0) (by rw [hd,zero_mul])
  obtain ⟨T,b⟩ := w.tail
  obtain ⟨_,_,hn⟩ := w.bend b a (t.quiet a hs) hv
  apply a.jet.test 2 (-5) 0 (by decide) (by decide) (by decide)
  push_cast
  apply mul_left_cancel₀ hn
  linear_combination 1/4*s.coeff 6*h₂ - s.coeff 7*h₁

end

include h a in
theorem Column.ratio [IsAlgClosed K] {d : K} (hs : row 34 1 P = 0)
    (hv : Flow (border (ramify 34 P)) (border (ramify 51 Q))
      (row 34 2 P) (row 51 2 Q) z v c) (ht : entry P 1 41 = -12*d) :
    v ≠ 0 ∧ 116*d+406*z-49*v*f.coeff 1 = 0 := by
  obtain ⟨T,b⟩ := h.marked.tail
  obtain ⟨h₁,h₂,hn⟩ := h.marked.bend b a hs hv
  obtain ⟨U,hl,hr⟩ := h.first_row a b
  obtain ⟨he,hf⟩ := b.initial hr h₁
  rw [a.row₁] at he
  rw [(a.high hv).2,h₂] at hf
  rw [b.physical hr hl] at ht
  have h₀ : f.coeff 1 = -29*U.coeff 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 a.term.unit)
    linear_combination he
  have hw : 2*z+U.coeff 2+7*v*U.coeff 0 = 0 := by
    rw [h₀] at hf
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (17:K) ≠ 0)
      (pow_ne_zero 2 a.term.unit))
    linear_combination hf
  refine ⟨hn,?_⟩
  rw [h₀]
  linear_combination 203*hw + 29/3*ht

/-- The two alternatives needed from the exterior calculation. -/
def Patterns (P : Plane K) (M : ℕ → ℕ → K) : Prop :=
  (∃ c : K, c ≠ 0 ∧ M 7 2 = c*M 6 0 ∧ M 8 5 = 2*c*M 7 3) ∨
  (M 7 2 = 0 ∧ M 7 1 = 0 ∧ ∃ d : K, M 8 4 = d*M 7 3 ∧ entry P 1 41 = -12*d)

include h a in
theorem Column.exclude [IsAlgClosed K] {M : ℕ → ℕ → K}
    (t : Moments 21 γ P Q M) (ht : Patterns P M) : False := by
  rcases ht with ⟨c,hc,h₁,h₂⟩|⟨hs,hr,d,hd,he⟩
  · exact (h.values t).paired a hc h₁ h₂
  obtain ⟨z,v,c,hv,h₁,h₂⟩ := (h.values t).corrected a hs hr hd
  obtain ⟨hn,h₃⟩ := h.ratio a ((h.values t).quiet a hs) hv he
  apply a.jet.test 928 (-290) 49 (by decide) (by decide) (by decide)
  push_cast
  apply mul_left_cancel₀ hn
  linear_combination 116*s.coeff 6*h₂ - s.coeff 6*s.coeff 7*h₃ - 58*s.coeff 7*h₁

end J2.Seventeen
