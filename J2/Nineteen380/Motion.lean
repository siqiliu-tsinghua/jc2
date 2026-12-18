module

public import J2.Nineteen380.Quadratic
public import J2.IntegralTwo.Second

/-! # A nonconstant second correction is forced by the last three rows -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial IntegralAxis IntegralTwo

variable {K : Type*} [Field K] {P Q H₀ : Plane K} {J j h s u a b c d r t z : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable [CharZero K]

theorem bottom (hr : IntegralTwo.System A B F G H I N j h (C a) (C b))
    (ha : A.natDegree = 6) (hg : G.natDegree < 15) (hh : derivative H = 0)
    (h₀ : F * derivative T = C J*(X+C c))
    (h₁ : 2*A*derivative T+br 1 1 F M = C t)
    (h₂ : br 2 1 A M+br 1 2 F N = C d) (hn : J ≠ 0) : False := by
  have hA := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hf : F.natDegree ≤ 1 ∧ derivative T ≠ 0 := by
    have he : (C J*(X+C c)).natDegree = 1 := by rw [natDegree_C_mul hn,natDegree_X_add_C]
    rw [← h₀] at he
    obtain ⟨hF,hT⟩ := mul_ne_zero_iff.mp (ne_zero_of_natDegree_gt
      (show 0 < (F * derivative T).natDegree by omega))
    rw [natDegree_mul hF hT] at he
    exact ⟨by omega,hT⟩
  have hi : I.natDegree ≤ 10 := by
    by_contra! hu
    have ht := br_degree (i := 2) (l := 3) hA (ne_zero_of_natDegree_gt hu) (by omega)
    have he : br 2 3 A I = C a-br 1 4 F G := by
      have hw := hr.second
      have hz : br 0 5 H B = 0 := by simp [br,hh]
      norm_num [vari,hz] at hw
      linear_combination hw
    have hd := (natDegree_sub_le _ _).trans (max_le_max (natDegree_C a).le (br_le 1 4 F G))
    rw [← he] at hd
    omega
  have hn' : N.natDegree ≤ 6 := by
    by_contra! hu
    have ht := br_degree (i := 2) (l := 2) hA (ne_zero_of_natDegree_gt hu) (by omega)
    have he : br 2 2 A N = C b-br 1 3 F I := by
      have hw := hr.third
      have hz : br 0 4 H G = 0 := by simp [br,hh]
      rw [hz,add_zero] at hw
      exact eq_sub_of_add_eq hw
    have hd := (natDegree_sub_le _ _).trans (max_le_max (natDegree_C b).le (br_le 1 3 F I))
    rw [← he] at hd
    omega
  have hm : M.natDegree ≤ 3 := by
    by_contra! hu
    have ht := br_degree (i := 2) (l := 1) hA (ne_zero_of_natDegree_gt hu) (by omega)
    have hd := (natDegree_sub_le _ _).trans (max_le_max (natDegree_C d).le (br_le 1 2 F N))
    rw [← h₂,add_sub_cancel_right] at hd
    omega
  have hd := (natDegree_sub_le _ _).trans (max_le_max (natDegree_C t).le (br_le 1 1 F M))
  rw [← h₁,add_sub_cancel_right,natDegree_mul (mul_ne_zero (by norm_num) hA) hf.2,
    natDegree_mul (by norm_num) hA] at hd
  omega

structure Motion (A B H : Polynomial K) (j s u a b d : K) : Prop where
  degA : A.natDegree = 6
  degB : B.natDegree = 15
  degH : H.natDegree < 6
  jn : j ≠ 0
  angle : br 2 5 A B = C j
  degree : 3 < (flow 3 2 s u A).natDegree
  width : (4*A*H-flow 3 2 s u A^2).natDegree ≤ 6
  response : 2*H-flow 3 1 s u (flow 3 2 s u A) = flow 3 2 a b A+C d

theorem motion (m : QuadraticPair 6 3 P Q R J) :
    ∃ A B H : K[X], ∃ j s u a b d : K, Motion A B H j s u a b d := by
  obtain ⟨j,h,a,b,c,d,t,hj,hr,h₀,h₁,h₂⟩ := data_rows m
  have ha : (coeffX P 2).natDegree = 6 := m.first.degree
  have hf := m.first.low 1 (by decide)
  have hh := m.first.low 0 (by decide)
  have hv : 3 < (coeffX P 1).natDegree := by
    by_contra! hn
    have hl : derivative (coeffX P 0) = 0 := by
      by_cases hz : coeffX P 0 = 0
      · rw [hz,map_zero]
      have hd := (natDegree_add_le _ _).trans (max_le_max m.width
        (natDegree_pow_le (p := coeffX P 1) (n := 2)))
      have hA := ne_zero_of_natDegree_gt (show 0 < (coeffX P 2).natDegree by omega)
      rw [sub_add_cancel,natDegree_mul (mul_ne_zero (by norm_num) hA) hz,
        natDegree_mul (by norm_num) hA] at hd
      apply derivative_of_natDegree_zero
      omega
    obtain ⟨hw,he,hf'⟩ := final_rows m h₀ h₁ h₂ hl
    exact bottom hr ha (m.second.low 4 (by decide)) hl hw he hf' m.jn
  obtain ⟨s,u,r,_,he,hg⟩ := hr.flow_first hj m.first.degree hf
  rw [he,hg] at hr
  obtain ⟨ht,hi⟩ := hr.subtract_square
  have h₃ := second_row ht hi
  have h₄ : (2*coeffX P 0-flow 3 1 s u (flow 3 2 s u (coeffX P 2))).natDegree < 2*3 := by
    apply (natDegree_sub_le ..).trans_lt
    refine max_lt ?_ ((flow_le ..).trans_lt (he ▸ hf))
    rw [← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans_lt hh
  obtain ⟨a,b,d,h₅⟩ := response (by decide) m.first.degree m.second.degree hj hr.angle h₄ h₃
  exact ⟨_,_,_,j,s,u,a,b,d,ha,m.second.degree,hh,hj,hr.angle,he ▸ hv,he ▸ m.width,h₅⟩

end J2.Nineteen380
