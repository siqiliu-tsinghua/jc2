module

public import J2.TwoFiftyFive.Nine.Exclude

/-! # Reflecting the sloping exchange at the outer fivefold root -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Moment TwoFiftyFive.Nine

variable {K : Type*} [Field K] {P Q R T U V W A B : Plane K}
    {f g D : Polynomial K} {a b α β z J : K} {m n e i j : ℕ}
open TwoTen.Ten (cross)

structure Slope (T : Plane K) (m n : ℕ) : Prop where
  height : Bound (axis 1) T m
  degree : Bound (dir 1 1) T (↑(n+m:ℕ))

theorem Slope.trap (h : Slope T m n) : Trapezoid (cross m T) 1 m n := by
  constructor
  · intro d hd
    obtain ⟨u,_,rfl⟩ := reindex_hit hd
    rw [wt_axis,idx_left,wt_axis]; omega
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit hd
  have hh := h.degree u hu
  have hv := h.height u hu
  rw [wt_dir] at hh
  rw [wt_axis] at hv
  rw [wt_dir,idx_left,idx_right,wt_axis]; omega

theorem Slope.back (h : Slope T m n) :
    Moment.tilt 1 m n (cross m T) = reindex (dir 1 1) (↑(n+m:ℕ)) 1 T := by
  rw [T.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hv := h.height d hd
  rw [wt_axis] at hv
  rw [Moment.tilt,LinearMap.comp_apply,TwoTen.Ten.cross,reindex_monomial,reindex_monomial,
    reindex_monomial,reindex_monomial,wt_axis,wt_axis,idx_left,idx_right,wt_dir,
    wt_dir,idx_left,idx_right,one_mul]
  congr 3 <;> omega

theorem reflected_source (ht : Slope T 10 24) (hu : Slope U 15 36)
    (hj : localJac 4 6 T U = MvPolynomial.C J*x K^9*vertical D) (hd : D.natDegree = 2) :
    Moment.Order (Moment.tilt 1 10 24 (cross 10 T)) (Moment.tilt 1 15 36 (cross 15 U)) 30 45 2 := by
  have hv : Bound (dir 1 1) (localJac 4 6 T U) 11 := by
    rw [hj]
    have hy : Bound (dir 1 1) (vertical D) 2 := by
      intro d hh
      have h₁ := vertical_axis D _ hh
      have h₂ := vertical_w hd _ hh
      rw [wt_axis] at h₁
      rw [TwoFiftyFive.Nine.w,wt_dir] at h₂
      rw [wt_dir]
      omega
    exact (((bound_x K _).pow 9).C_mul J).mul hy
  have hp : Bound (inward (-1) (-1)) T 34 := ht.degree
  have hq : Bound (inward (-1) (-1)) U 51 := hu.degree
  have he := reindex_inward hp hq 4 6
  rw [reindex_int_mul] at he
  erw [Moment.Order,ht.back,hu.back]
  change x K^73 ∣ localJac (-1*4+34) (-1*6+51)
    (reindex (inward (-1) (-1)) 34 1 T) (reindex (inward (-1) (-1)) 51 1 U)
  rw [he]
  apply dvd_mul_of_dvd_right
  apply x_pow_dvd
  intro d hh
  obtain ⟨u,hu,rfl⟩ := reindex_hit hh
  have hv' := hv u hu
  rw [wt_dir] at hv'
  rw [idx_left,wt_inward]; omega

theorem pole_trap (b : K) : Trapezoid (pole b^9) 1 0 9 := by
  have ht : Bound (dir (-1) 1) (pole b) 1 :=
    (bound_y _ _).sub ((bound_C _ _).mono (by decide))
  exact ⟨(pole_box b 9).left,(ht.pow _).mono (by decide)⟩

theorem reflected_power (ht : Slope T 10 24) (hu : Slope U 15 36)
    (hj : localJac 4 6 T U = MvPolynomial.C J*x K^9*vertical D) (hd : D.natDegree = 2)
    (b : K) : Moment.Power (Moment.tilt 1 10 24 (cross 10 T))
      (Moment.tilt 1 15 45 (pole b^9*cross 15 U)) 30 45 2 := by
  refine ⟨_,45,1,?_,rfl,reflected_source ht hu hj hd⟩
  rw [pow_one]
  change _ ∣ Moment.tilt 1 (0+15) (9+36) _
  erw [(pole_trap b).tilt_mul hu.trap]
  exact dvd_mul_left _ _

theorem limits [CharZero K] [IsAlgClosed K] (ht : Slope T 10 24) (hu : Slope U 15 36)
    (hj : localJac 4 6 T U = MvPolynomial.C J*x K^9*vertical D) (hd : D.natDegree = 2)
    (hp : (slice (cross 10 T) 24).eval 0 = 1) (hb : Bound (axis 0) W 9)
    (hw : x K^10 ∣ pole b^9*cross 15 U-cross 10 T*W) : Limits W := by
  have hp' : Trapezoid (cross 10 T) 1 10 24 := ht.trap
  have hq : Trapezoid (pole b^9*cross 15 U) 1 15 45 := (pole_trap b).mul hu.trap
  rw [slice_border] at hp
  have hz := hp'.quotient (d := 9) (e := 21) hq (hp.trans_ne one_ne_zero) hb hw
  have hm := tilt_four hp' hq hz (by decide) rfl rfl hw
  have hr (i j : ℕ) (hi : i ≤ 9) (he : 9-i = j) :
      slice (Moment.tilt 1 9 21 W) j = reflect (21+1*i) (coeffX W i) :=
    he ▸ hz.reflection hi
  rw [hr 6 3 (by decide) rfl,hr 7 2 (by decide) rfl,hr 8 1 (by decide) rfl,
    hr 9 0 (by decide) rfl] at hm
  have hh := hm.sloped (by decide) (by decide) (by decide) (hp'.top hp)
    (reflected_power ht hu hj hd b) (by decide) (i := 18) (by decide) (k := 3) (by decide) rfl
    (hz.degree 6) (hz.degree 7) (hz.degree 8) (hz.degree 9)
  rw [coeff_reflect,revAt_le (by decide : 18 ≤ 21+1*6)] at hh
  exact hh

theorem exclude [CharZero K] [IsAlgClosed K] (h : OrbitData P Q f a J)
    (ht : ExchangeRows 2 P T a D) (hu : ExchangeRows 3 Q U a D)
    (hj : localJac 4 6 T U = MvPolynomial.C (J/2)*x K^9*vertical D)
    (hp : Slope T 10 24) (hq : Slope U 15 36) : False := by
  obtain ⟨_,_,_,_,he⟩ := h.terminal ht hu hj (fun _ hb hw =>
    limits hp hq hj ht.dd (ht.unit h.first h.monic h.degree) hb hw)
  exact he.impossible

end J2.WideNine
