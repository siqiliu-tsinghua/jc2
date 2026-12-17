module

public import J2.Fourteen345.Clock
public import J2.GD.QuadraticVariation
public import J2.Residue.NextAmplitude
public import J2.TwoRoots.Bracket
public import J2.FiveOrbit.Weight
public import J2.GD.Terminal

/-! # The nonzero quadratic displacement at the first angular layer -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {A B a b : K[X]} {w c J u v : K}
    {m i j : ℕ}

structure Move (A B a b : K[X]) (w c : K) : Prop where
  first : a = C w*(X^2*derivative A-X*A)
  second : 4*b = C w*(4*X^2*derivative B-5*X*B)-C c*A

theorem Move.read (h : Move A B a b w c) (ha : 2 ≤ A.natDegree)
    (hu : Amplitude A (X^(j+1)*B) u)
    (hv : Amplitude (A^2) (A*(X^j*b)-a*(X^j*B)) v) :
    4*v = -(4*(j:K)+9)*w*u := by
  have ht := ((Amplitude.deriv ha (X^(j+2)*B)).scale (4*w)).sub
    (hu.extend.scale ((4*(j:K)+9)*w))
  rw [mul_zero,zero_sub,← neg_mul,← neg_mul] at ht
  apply (hv.scale 4).unique
  apply ht.congr
  refine ⟨-C c*X^j,?_⟩
  rw [derivative_mul,derivative_pow,derivative_X,C_eq_natCast]
  simp only [map_mul,map_natCast,map_ofNat,map_add,Nat.cast_add,Nat.cast_ofNat,pow_add,
    show j+2-1 = j+1 by omega,pow_one]
  linear_combination A*X^j*h.second-4*X^j*B*h.first

private theorem row (h : Bound (inward 1 5) P (-((1:ℤ)*m))) (j : ℕ) :
    (coeffX (focus 1 5 m P) 1).coeff j = entry (zoom 1 5 P) (1+m) j := by
  rw [coeffX_coeff,zoom_eq (m := m) (by simpa using h),entry_pad]
  simp [focus]

private theorem gap (h : Bound (inward 1 5) P (-((1:ℤ)*m))) (he : ¬1+m ≡ j [MOD 5]) :
    (coeffX (focus 1 5 m P) 1).coeff j = 0 := by
  rw [row h]
  exact entry_zoom_zero _ (by decide : 0 < 5) (by simpa using he)

private theorem bounds (h : Bound (inward 1 5) P (-((1:ℤ)*56))) :
    (coeffX (focus 1 5 56 P) 1).natDegree ≤ 57 ∧
    (coeffX (focus 1 5 56 P) 1).coeff 57 = (border P).coeff 57 := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [row (m := 56) h,← slice_coeff,slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  rw [row (m := 56) h,← show 5*0+1*57 = 1+56 from rfl,entry_zoom 1 (by decide : 0 < 5),entry,border_coeff]

variable [CharZero K]

omit [CharZero K] in
private theorem first_eq (h : localJac 4 5 P Q = x K^0*vertical (C J)) :
    3*coeffX P 1*derivative (border Q)-5*derivative (coeffX P 1)*border Q+
      4*border P*derivative (coeffX Q 1)-4*derivative (border P)*coeffX Q 1 = 0 := by
  have hx := congrArg (fun U => coeffX U 1) h
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num at hx
  linear_combination hx

private theorem shape (hL : 4*A*derivative B-5*derivative A*B = C J)
    (hn : J ≠ 0) (h : 3*a*derivative B-5*derivative a*B+
      4*A*derivative b-4*derivative A*b = 0)
    (ha : A.natDegree = 56) (hd : a.natDegree ≤ 57)
    (hA : X ∣ A) (hD : X^2 ∣ a) (hE : X ∣ b) :
    ∃ w c, Move A B a b w c := by
  obtain ⟨W,c,hW,h₁,h₂⟩ := GD.consecutive_variation (m := 4) (A := A) (B := B)
    (a := a) (b := b) (L := J) (by omega) (by norm_num; exact hL) hn (by norm_num; exact h)
    (by omega)
  norm_num at h₂
  have hw : X^2 ∣ W := by
    rw [← GD.xpow_cancel (f := 2*C J) (by simp [hn])]
    rw [show 2*C J*W = 2*C c*A^2-10*B*a+8*(A*b) by
      linear_combination -2*W*hL+5*B*h₁-A*h₂]
    apply dvd_add
    · exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 2) _)
        (dvd_mul_of_dvd_right hD _)
    exact dvd_mul_of_dvd_right (by rw [sq]; exact mul_dvd_mul hA hE) _
  obtain ⟨U,hU⟩ := hw
  have hdU : U.natDegree = 0 := by
    by_cases hu : U = 0
    · simp [hu]
    rw [hU,natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hW
    omega
  have hr : W = C (U.coeff 0)*X^2 := by rw [← eq_C_of_natDegree_eq_zero hdU,hU,mul_comm]
  rw [hr] at h₁ h₂
  norm_num [derivative_mul,derivative_pow,map_ofNat] at h₁ h₂
  refine ⟨U.coeff 0,c,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
    linear_combination h₁
  apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  linear_combination h₂

theorem variation (t : Tie P Q 4 5 14 1 5) (ht : (border P).coeff 57 ≠ 0)
    (he : EndForm 4 5 14 5 (initialCol P 1 5 56) (initialCol Q 1 5 70) u J)
    (hn : J ≠ 0)
    (hj : localJac 4 5 (focus 1 5 56 P) (focus 1 5 70 Q) = x K^0*vertical (C J)) :
    ∃ w c, w ≠ 0 ∧ Move (initialCol P 1 5 56) (initialCol Q 1 5 70)
      (coeffX (focus 1 5 56 P) 1) (coeffX (focus 1 5 70 Q) 1) w c := by
  have hd : X^2 ∣ coeffX (focus 1 5 56 P) 1 := X_pow_dvd_iff.mpr (by
    intro j hj
    interval_cases j <;> exact gap t.first (by decide))
  obtain ⟨hle,hh⟩ := bounds t.first
  obtain ⟨w,c,h⟩ := shape (A := border (focus 1 5 56 P)) (B := border (focus 1 5 70 Q))
    he.eqn hn (first_eq hj) he.da hle
    (X_dvd_iff.mpr (he.first _ (by decide) (by decide))) hd
    (X_dvd_iff.mpr (gap t.second (by decide)))
  refine ⟨w,c,fun hw => ht ?_,h⟩
  rw [← hh,h.first,hw,map_zero,zero_mul,coeff_zero]

end J2.Fourteen345
