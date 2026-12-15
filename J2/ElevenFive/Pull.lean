module

public import J2.ElevenFive.Frame
public import J2.Eleven.Pull
public import J2.GD.Light

/-! # Pulling the three light roots through the outer shear -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Moment Residue Light MvPolynomial

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

variable {T I : Plane K} {u : Polynomial K}

theorem pull_term {a l : ℕ} (hi : i ≤ 4*n) (hj : 11*n ≤ 3*i+j) (c : K)
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^3)) :
    Deep a l (MvPolynomial.C c*((x K*I)^i*(T^(3*i+j-11*n)*
        (1+x K*I*Polynomial.aeval T u)^(4*n-i))) -
      I^(4*n)*T^n*(MvPolynomial.C c*(x K^i*T^j))) := by
  have he := sub_dvd_pow_sub_pow (1+x K*I*Polynomial.aeval T u) (I*T^3) (4*n-i)
  have h₁ : I^i*I^(4*n-i) = I^(4*n) := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h₂ : T^(3*i+j-11*n)*(T^3)^(4*n-i) = T^n*T^j := by
    rw [← pow_mul,← pow_add,← pow_add,show 3*i+j-11*n+3*(4*n-i) = n+j by omega]
  apply hh.dvd
  have h₃ := dvd_mul_of_dvd_right he
    (MvPolynomial.C c*(x K*I)^i*T^(3*i+j-11*n))
  convert h₃ using 1
  rw [mul_sub]
  congr 1
  · ring
  rw [mul_pow,mul_pow,mul_assoc (I^(4*n)),← h₁,show T^n*(MvPolynomial.C c*(x K^i*T^j)) =
      MvPolynomial.C c*x K^i*(T^n*T^j) by ring,← h₂]
  ring

theorem Frame.pull {a l : ℕ} (h : Frame n P)
    (hv : Deep a l (subst (x K) T P))
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^3)) :
    Deep a l (subst (x K*I) T (reindex (axis 1) (↑(4*n:ℕ)) 0 (translateY u (angular n P)))) := by
  suffices hd : Deep a l (subst (x K*I) T
      (reindex (axis 1) (↑(4*n:ℕ)) 0 (translateY u (angular n P))) -
      I^(4*n)*T^n*subst (x K) T P) by
    simpa using hd.add (hv.dvd (dvd_mul_left _ (I^(4*n)*T^n)))
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply bound_sum
  intro d hd
  have h₁ := h.box.left _ hd
  have h₂ := h.box.right _ hd
  have h₃ := h.low _ hd
  rw [wt_axis] at h₁ h₂
  rw [wt_inward] at h₃
  have hi : d 0 ≤ 4*n := by omega
  have hl : 11*n ≤ 3*d 0+d 1 := by omega
  rw [angular_monomial _ _ _ hi (by omega),Eleven.reversed_term u (by rw [idx_right]; omega),
    idx_left,idx_right,Nat.sub_sub_self hi,monomial_pair]
  simp only [map_mul,map_pow,map_add,map_one,subst_C,subst_x,subst_y,Eleven.apply_vertical]
  exact pull_term hi hl _ hh

theorem Frame.probe {a l : ℕ} (h : Frame n P) (ha : 0 < a) (hl : 0 < l)
    (hv : Deep a l (subst (x K) T P)) (hz : (border T).eval 0 ≠ 0)
    (ht : (derivative (border T)).eval 0 ≠ 0) (u : Polynomial K) :
    ∃ v : Probe K, Deep a l (v.app (reindex (axis 1) (↑(4*n:ℕ)) 0
      (translateY u (angular n P)))) := by
  let W := T^3-x K*Polynomial.aeval T u
  have hw : (border W).eval 0 ≠ 0 := by simp [W,hz]
  obtain ⟨I,hi⟩ := inverse_to ha hw rfl l
  have hu : (border I).eval 0 ≠ 0 := by
    intro hI
    have hh := hi.coeff (i := 0) (by omega)
    simp [coeff_zero_eq_eval_zero,hI] at hh
  refine ⟨⟨I,T,hu,ht⟩,h.pull hv ?_⟩
  show Deep a l (1+x K*I*Polynomial.aeval T u-I*T^3)
  rwa [show 1+x K*I*Polynomial.aeval T u-I*T^3 = 1-W*I by dsimp [W]; ring]

variable [CharZero K] [IsAlgClosed K]

theorem Column.light (h : Column P Q f J) :
    ∃ T : Plane K, Deep 4 12 (subst (x K) T P) ∧ (border T).eval 0 ≠ 0 ∧
      (derivative (border T)).eval 0 ≠ 0 := by
  classical
  obtain ⟨β,hβ,hf⟩ := h.shape
  have ho : f.rootMultiplicity β = 1 := by
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (by simp [IsRoot,hβ]),rootMultiplicity_X_sub_C,ite_eq_left rfl]
  have hs : Starts (center β P) 3 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))
    (by rw [h.first,order_pow h.monic.ne_zero,ho])
  have hj : localJac 12 20 (center β P) (center β Q) = MvPolynomial.C J*x K^29 := by
    rw [center,localJac_subst_y]
    rw [show localJac 12 20 P Q = MvPolynomial.C J*x K^29 from h.equation]
    simp [y]
  obtain ⟨U,path,_,hb⟩ := GD.light_lower (E := 12) (F := 20) (c := 3) hs
    (by decide) (by decide) hj h.jn (by decide +kernel)
  have hd : Deep 4 12 U :=
    (weaken (u := 4) (v := 1) hb (by decide) (by decide))
  obtain ⟨p,hp,rfl⟩ := Light.arc path
  exact ⟨_,hd,by simp [border_along,hp,hβ],by simp [border_along]⟩

theorem Data.light (h : Data P Q R f J) :
    ∃ T : Plane K, Deep 4 12 (subst (x K) T P) ∧ (border T).eval 0 ≠ 0 ∧
      (derivative (border T)).eval 0 ≠ 0 := h.column.light

omit [IsAlgClosed K] in
theorem Frame.shift (h : Frame 3 P) (ha : Far P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (translateY u (angular 3 P)) (↑(3:ℕ)) := by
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
  have hh := dual_dvd hs hl h.box hf (by omega) hd ht (hq.trans_ne hp)
  rw [he] at hh
  obtain ⟨q',hq',hd'⟩ := truncate_shift (by decide) hh
  exact Bound.swap (d := 3) h.bound hq' hd'

theorem Data.width (h : Data P Q R f J) (hp : Frame 3 P) (ha : Far P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      let U := translateY u (angular 3 P)
      (3*border U*coeffX U 2 - coeffX U 1^2).natDegree ≤ 16 := by
  obtain ⟨u,hu,hb⟩ := hp.shift ha
  obtain ⟨T,ht,h₀,h₁⟩ := h.light
  obtain ⟨v,hh⟩ := hp.probe (by decide) (by decide) ht h₀ h₁ u
  exact ⟨u,hu,v.reflected_cubic (a := 4) (by decide) hb (hp.vertical.translateY u) hh⟩

end J2.ElevenFive
