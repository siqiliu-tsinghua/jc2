module

public import J2.Fourteen.Frame
public import J2.Eleven.Pull
public import J2.GD.Light

/-! # Pulling the four light roots through the outer shear -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Moment Residue Light MvPolynomial

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

variable {T I : Plane K} {u : Polynomial K}

theorem pull_term {a l : ℕ} (hi : i ≤ 3*n) (hj : 14*n ≤ 5*i+j) (c : K)
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^5)) :
    Deep a l (MvPolynomial.C c*((x K*I)^i*(T^(5*i+j-14*n)*
        (1+x K*I*Polynomial.aeval T u)^(3*n-i))) -
      I^(3*n)*T^n*(MvPolynomial.C c*(x K^i*T^j))) := by
  have he := sub_dvd_pow_sub_pow (1+x K*I*Polynomial.aeval T u) (I*T^5) (3*n-i)
  have h₁ : I^i*I^(3*n-i) = I^(3*n) := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h₂ : T^(5*i+j-14*n)*(T^5)^(3*n-i) = T^n*T^j := by
    rw [← pow_mul,← pow_add,← pow_add,show 5*i+j-14*n+5*(3*n-i) = n+j by omega]
  apply hh.dvd
  have h₃ := dvd_mul_of_dvd_right he
    (MvPolynomial.C c*(x K*I)^i*T^(5*i+j-14*n))
  convert h₃ using 1
  rw [mul_sub]
  congr 1
  · ring
  rw [mul_pow,mul_pow,mul_assoc (I^(3*n)),← h₁,show T^n*(MvPolynomial.C c*(x K^i*T^j)) =
      MvPolynomial.C c*x K^i*(T^n*T^j) by ring,← h₂]
  ring

theorem Frame.pull {a l : ℕ} (h : Frame n P)
    (hv : Deep a l (subst (x K) T P))
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^5)) :
    Deep a l (subst (x K*I) T (reindex (axis 1) (↑(3*n:ℕ)) 0 (translateY u (angular n P)))) := by
  suffices hd : Deep a l (subst (x K*I) T
      (reindex (axis 1) (↑(3*n:ℕ)) 0 (translateY u (angular n P))) -
      I^(3*n)*T^n*subst (x K) T P) by
    simpa using hd.add (hv.dvd (dvd_mul_left _ (I^(3*n)*T^n)))
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply bound_sum
  intro d hd
  have h₁ := h.box.left _ hd
  have h₂ := h.box.right _ hd
  have h₃ := h.low _ hd
  rw [wt_axis] at h₁ h₂
  rw [wt_inward] at h₃
  have hi : d 0 ≤ 3*n := by omega
  have hl : 14*n ≤ 5*d 0+d 1 := by omega
  rw [angular_monomial _ _ _ hi (by omega),Eleven.reversed_term u (by rw [idx_right]; omega),
    idx_left,idx_right,Nat.sub_sub_self hi,monomial_pair]
  simp only [map_mul,map_pow,map_add,map_one,subst_C,subst_x,subst_y,Eleven.apply_vertical]
  exact pull_term hi hl _ hh

theorem Frame.probe {a l : ℕ} (h : Frame n P) (ha : 0 < a) (hl : 0 < l)
    (hv : Deep a l (subst (x K) T P)) (hz : (border T).eval 0 ≠ 0)
    (ht : (derivative (border T)).eval 0 ≠ 0) (u : Polynomial K) :
    ∃ v : Probe K, Deep a l (v.app (reindex (axis 1) (↑(3*n:ℕ)) 0
      (translateY u (angular n P)))) := by
  let W := T^5-x K*Polynomial.aeval T u
  have hw : (border W).eval 0 ≠ 0 := by simp [W,hz]
  obtain ⟨I,hi⟩ := inverse_to ha hw rfl l
  have hu : (border I).eval 0 ≠ 0 := by
    intro hI
    have hh := hi.coeff (i := 0) (by omega)
    simp [coeff_zero_eq_eval_zero,hI] at hh
  refine ⟨⟨I,T,hu,ht⟩,h.pull hv ?_⟩
  show Deep a l (1+x K*I*Polynomial.aeval T u-I*T^5)
  rwa [show 1+x K*I*Polynomial.aeval T u-I*T^5 = 1-W*I by dsimp [W]; ring]

variable [CharZero K] [IsAlgClosed K]

theorem Marked.light (h : Marked P Q f J) :
    ∃ T : Plane K, Deep 3 12 (subst (x K) T P) ∧ (border T).eval 0 ≠ 0 ∧
      (derivative (border T)).eval 0 ≠ 0 := by
  classical
  obtain ⟨β,hβ,hf⟩ := h.shape
  have ho : f.rootMultiplicity β = 1 := by
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by simp [IsRoot,hβ]),rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have hs : Starts (center β P) 4 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (by rw [h.first,order_pow h.monic.ne_zero,ho])
  have hj : localJac 12 15 (center β P) (center β Q) = MvPolynomial.C J*x K^25 := by
    rw [center,localJac_subst_y]
    rw [show localJac 12 15 P Q = MvPolynomial.C J*x K^25 from h.equation]
    simp [y]
  obtain ⟨U,path,_,hb⟩ := GD.light_lower (E := 12) (F := 15) (c := 2) hs
    (by decide) (by decide) hj h.jn (by decide +kernel)
  have hd : Deep 3 12 U :=
    (weaken (u := 3) (v := 1) hb (by decide) (by decide))
  obtain ⟨p,hp,rfl⟩ := Light.arc path
  exact ⟨_,hd,by simp [border_along,hp,hβ],by simp [border_along]⟩

omit [IsAlgClosed K] in
theorem Frame.shift (h : Frame 4 P) (b : Box P 12 60) (ha : Far P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (translateY u (angular 4 P)) (↑(4:ℕ)) := by
  rcases ha with ha|⟨s,l,p,hs,hl,he,hp,hf,hd⟩
  · refine ⟨0,by simp,?_⟩
    rw [translateY,map_zero,add_zero,subst_id]
    intro d hd
    obtain ⟨v,hv,rfl⟩ := angular_hit h hd
    have ht := ha v hv
    rw [wt_dir,dir_one] at ht
    rw [wt_axis,idx_left]
    omega
  obtain ⟨q,hq,ht⟩ := invert_arc p l
  have hh := dual_dvd hs hl b hf (by omega) hd ht (hq.trans_ne hp)
  rw [he] at hh
  obtain ⟨q',hq',hd'⟩ := truncate_shift (by decide) hh
  rw [h.narrow_eq b]
  exact Bound.swap (d := 5) (h.narrow_bound b) hq' hd'

end J2.Fourteen
