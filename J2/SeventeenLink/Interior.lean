module

public import J2.SeventeenLink.Weighted
public import J2.SeventeenLink.Scalar
public import J2.SeventeenLink.Tail

/-! # The three initial coefficients of the second horizontal row -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

open Seventeen
variable {Z : K[X]}

/-- The low coefficients coming from the two variations at the marked point. -/
structure Inside (P : Plane K) (F S Z : K[X]) (z d : K) (n : ℕ := 4) : Prop where
  first : border P = X^34*(X^2-1)^4
  degree : Z.natDegree ≤ n
  primitive : coeffX P 1 = X^31*firstOp ((X^2-1)^2) Z
  odd : entry P 1 32 = 0
  high : entry P 1 33 = 34*z+29*(-1/8)*F.coeff 1
  deep : X^28 ∣ coeffX P 2
  low : entry P 2 28 = F.coeff 2
  middle : entry P 2 29 = 0
  second : entry P 2 30 = 31*z*F.coeff 1+26*(-1/8)*F.coeff 2
  base : F.coeff 1 = -29*Z.coeff 0
  move : 2*z+Z.coeff 2+7*(-1/8)*Z.coeff 0 = 0
  sixth : S.coeff 6 ≠ 0
  seventh : S.coeff 7 ≠ 0
  anchor : z*S.coeff 6+5*(-1/8)*S.coeff 7 = 0
  correct : d*S.coeff 7 = -4*z*S.coeff 7-8*(-1/8)*S.coeff 8
  site : ∃ (Q : Plane K) (G : K[X]) (u J : K), Site P Q F G S u J

theorem inner₂ (h : Site P Q F G S u J) :
    (border (Seventeen.ramify 34 P)).coeff 28 = u^2*F.coeff 2 := by
  have e := congrArg (fun W : K[X] => W.coeff (2*3)) h.term.small.eqn
  rw [coeff_reflect,revAt_le (by decide),coeff_C_mul,coeff_expand_mul (by decide)] at e
  exact e

theorem deep₂ (h : Site P Q F G S u J) : X^28 ∣ coeffX P 2 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeffX_coeff]
  by_contra hn
  have hs := h.p _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hs
  omega

variable [CharZero K]

theorem variation₂ (h : Site P Q F G S u J) (hu : u = 1)
    (hv : Flow (border (Seventeen.ramify 34 P)) (border (Seventeen.ramify 51 Q))
      (Seventeen.row 34 2 P) (Seventeen.row 51 2 Q) z v c) :
    entry P 2 28 = F.coeff 2 ∧ entry P 2 30 = 31*z*F.coeff 1+26*v*F.coeff 2 := by
  have ht := row_entry (d := 34) (i := 0) (j := 28) (k := 2) h.p rfl
  rw [Seventeen.row,coeffX_zero,inner₂ h,hu,one_pow,one_mul] at ht
  refine ⟨ht.symm,?_⟩
  have h₂ := congrArg (fun F : K[X] => F.coeff 30) hv.first
  rw [coeff_ofNat_mul,row_entry (d := 34) (k := 2) (i := 2) (j := 30) h.p rfl] at h₂
  simp only [mul_assoc,mul_add,add_mul,coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_derivative] at h₂
  norm_num [h.inner,inner₂ h,hu] at h₂
  linear_combination h₂/3

variable [IsAlgClosed K]

theorem inside_of_moments (g : Marked 21 P Q f J) (hr : f.rootMultiplicity 1 = 2)
    (hh : (coeffX P 1).natDegree ≤ 39+n)
    (ht : ∀ T, Values P Q T → T 7 2 = 0 ∧ T 7 1 = 0 ∧ T 8 4 = d*T 7 3) :
    ∃ F S Z z, Inside P F S Z z d n := by
  obtain ⟨T,tt⟩ := Marked.table g
  obtain ⟨F,G,S,a⟩ := g.site
  obtain ⟨h₂,h₁,h₄⟩ := ht T tt
  obtain ⟨z,v,c,hv,hz,hd⟩ := tt.corrected a h₂ h₁ h₄
  have hs := tt.quiet a h₂
  obtain ⟨R,b⟩ := g.tail
  obtain ⟨hl,hb,_⟩ := g.bend b a hs hv
  obtain ⟨L,hL⟩ := g.clock
  obtain rfl := tail_square b hL g.degree hl hr
  have hu : f.coeff 17 = 1 := by rw [b.low]; norm_num [coeff_zero_eq_eval_zero]
  have hc : ((X^2-1:K[X])^2).coeff 2 = -2 := by
    norm_num [sq,convolution,Finset.sum_range_succ,coeff_X,coeff_one]
  rw [hc,hu] at hb
  obtain rfl : v = -1/8 := by linear_combination -hb/16
  obtain ⟨Z,hZ,hP⟩ := g.first_row_le a b hh
  have hh₁ := (a.high hv).2
  rw [hu,one_pow,mul_one,mul_one] at hh₁
  obtain ⟨hp,hq⟩ := b.initial hP hl
  rw [a.row₁,hu,one_pow,one_mul,mul_one] at hp
  rw [hh₁,hu,hp,hc] at hq
  obtain ⟨h₂₈,h₃₀⟩ := variation₂ a hu hv
  refine ⟨F,S,Z,z,?_,hZ,hP,?_,hh₁,deep₂ a,h₂₈,?_,h₃₀,hp,?_,
    a.jet.sixth,a.jet.seventh,hz,hd,⟨Q,G,_,J,a⟩⟩
  · rw [g.first,b.factor,mul_pow,← pow_mul,← pow_mul]
  · rw [← row_entry (d := 34) (i := 1) a.p (by decide),hs,coeff_zero]
  · rw [← row_entry (d := 34) (i := 1) a.p (by decide),hs,coeff_zero]
  · linear_combination hq/17

theorem Gap.inside (h : Gap 27 1 21 27 3 U V P Q) (g : Marked 21 P Q f J)
    (hr : f.rootMultiplicity 1 = 2) (hw : (border U).rootMultiplicity 1 = 12)
    (he : M.eval 0 = 1) (ht : Bound (inward 4 1) (translateY M U) (-48)) :
    ∃ F S Z z, Inside P F S Z z (-(M.coeff 2)) := by
  refine inside_of_moments g hr ?_ (fun _ => h.moments g hw he ht)
  have hz := zoom_degree U (42+1)
  rw [show zoom 1 1 U = x K^42*P from h.first,coeffX_pad] at hz
  exact hz

end J2.SeventeenLink
