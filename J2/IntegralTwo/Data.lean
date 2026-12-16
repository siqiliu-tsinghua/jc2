module

public import J2.IntegralTwo.Second

/-! # The forced affine motion and the quadratic discriminant bound -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable [CharZero K]

theorem nonzero (ha : A.natDegree = 8) (hv : v ≠ 0)
    (hw : (4*A*H-F^2).natDegree ≤ 8)
    (he : br 2 2 A N + br 1 3 F I + br 0 4 H G = C v*X+C t) : F ≠ 0 := by
  rintro rfl
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hd : derivative H = 0 := by
    by_cases hh : H = 0
    · rw [hh,map_zero]
    rw [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_assoc,← map_ofNat C,
      natDegree_C_mul (by norm_num : (4:K) ≠ 0),natDegree_mul hn hh] at hw
    rw [eq_C_of_natDegree_eq_zero (by omega : H.natDegree = 0),derivative_C]
  have hb : br 2 2 A N = C v*X+C t := by
    simpa only [show br 1 3 0 I = 0 by simp [br],show br 0 4 H G = 0 by simp [br,hd],
      add_zero] using he
  obtain ⟨a,ha'⟩ := remove_top ha (by decide) N
  have he' : br 2 2 A (N-C a*A) = C v*X+C t := by
    rw [br_sub,hb,show br 2 2 A A = 0 by unfold br; ring,mul_zero,sub_zero]
  by_cases hg : N-C a*A = 0
  · rw [hg,show br 2 2 A 0 = 0 by simp [br]] at he'
    have := congrArg (fun f : K[X] => f.coeff 1) he'
    simp at this
    exact hv this.symm
  have := br_degree (i := 2) (l := 2) hn hg (by omega)
  rw [he'] at this
  have hl : (C v*X+C t).natDegree ≤ 1 := by compute_degree!
  omega

structure Data (A B H : Polynomial K) (j s u a b d : K) : Prop where
  degA : A.natDegree = 8
  degB : B.natDegree = 20
  degH : H.natDegree < 8
  jn : j ≠ 0
  angle : br 2 5 A B = C j
  motion : s ≠ 0 ∨ u ≠ 0
  width : (4*A*H-flow 4 2 s u A^2).natDegree ≤ 8
  response : 2*H-flow 4 1 s u (flow 4 2 s u A) = flow 4 2 a b A+C d

theorem QuadraticPair.data (hm : QuadraticPair 3 4 P Q R J) :
    ∃ A B H : K[X], ∃ j s u a b d : K, Data A B H j s u a b d := by
  obtain ⟨j,h,v,w,t,hj,hv,hr⟩ := hm.four_rows
  have ha := hm.first.degree
  have hf := hm.first.low 1 (by decide)
  have hh := hm.first.low 0 (by decide)
  have hn := nonzero ha hv hm.width hr.third
  obtain ⟨s,u,r,_,he,hg⟩ := hr.flow_first hj ha hf
  rw [he,hg] at hr
  obtain ⟨h₁,h₂⟩ := hr.subtract_square
  have h₃ := second_row h₁ h₂
  have h₄ : (2*coeffX P 0-flow 4 1 s u (flow 4 2 s u (coeffX P 2))).natDegree < 2*4 := by
    apply (natDegree_sub_le ..).trans_lt
    refine max_lt ?_ ((flow_le ..).trans_lt (he ▸ hf))
    rw [← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans_lt hh
  obtain ⟨a,b,d,h₅⟩ := response (by decide) ha hm.second.degree hj hr.angle h₄ h₃
  refine ⟨_,_,_,j,s,u,a,b,d,ha,hm.second.degree,hh,hj,hr.angle,?_,he ▸ hm.width,h₅⟩
  by_contra! hz
  apply hn
  rw [he,hz.1,hz.2]
  simp [flow]

end J2.IntegralTwo
