module

public import J2.Moment.Read

/-! # Reciprocal coordinates at a sloping upper bound -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial

variable {K : Type*} [Field K] {P Q Z : Plane K} {m M n N l d e i j u v k : ℕ}

/-- In the column at X=0, the degree in Y grows by at most l per row. -/
structure Trapezoid (P : Plane K) (l m M : ℕ) : Prop where
  left : Bound (axis 0) P m
  right : Bound (dir (-(l:ℤ)) 1) P M

/-- X and Y are replaced by x^l/y and 1/x, respectively, and both
powers are cleared. This is the reciprocal chart of the tilted column. -/
def tilt (l m M : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (dir l 1) (↑(M+l*m:ℕ)) 0).comp (reindex (axis 0) m 1)

theorem Trapezoid.monomial_eq {t : Exponent} (hp : Trapezoid P l m M)
    (ht : t ∈ P.support) (a : K) :
    tilt l m M (monomial t a) = monomial (idx (M+l*t 0-t 1) (m-t 0)) a := by
  have hh := hp.left _ ht
  rw [wt_axis] at hh
  rw [tilt,LinearMap.comp_apply,reindex_monomial,reindex_monomial,wt_axis,wt_dir,
    idx_left,idx_right,Int.toNat_sub',Int.toNat_natCast]
  congr 3
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : t 0 ≤ m)]
  rw [show (M:ℤ)+l*m-((m-(t 0:ℤ))*l+t 1*1) = ↑(M+l*t 0:ℕ)-↑(t 1) by push_cast; ring]
  omega

theorem Trapezoid.intermediate (hp : Trapezoid P l m M) :
    Bound (dir l 1) (reindex (axis 0) m 1 P) (↑(M+l*m:ℕ)) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := reindex_hit ht
  have hh := hp.right _ hv
  rw [wt_dir] at hh
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp.left _ hv)),
    wt_axis,Nat.cast_add,Nat.cast_mul]
  linear_combination hh

theorem Trapezoid.mul (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N) :
    Trapezoid (P*Q) l (m+n) (M+N) :=
  ⟨by rw [Nat.cast_add]; exact hp.left.mul hq.left,
    by rw [Nat.cast_add]; exact hp.right.mul hq.right⟩

theorem Trapezoid.tilt_mul (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N) :
    tilt l (m+n) (M+N) (P*Q) = tilt l m M P * tilt l n N Q := by
  rw [tilt,tilt,tilt,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    Nat.cast_add (m := m),hp.left.reindex_mul hq.left,← hp.intermediate.reindex_mul hq.intermediate,
    ← Nat.cast_add,show M+N+l*(m+n) = M+l*m+(N+l*n) by ring]

theorem Trapezoid.read (hp : Trapezoid P l m M) (hi : i+v = m) (hj : j+u = M+l*i) :
    entry (tilt l m M P) u v = entry P i j := by
  unfold entry
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hx := hp.left t ht
  have hy := hp.right t ht
  rw [wt_axis] at hx
  rw [wt_dir,mul_neg,mul_comm (t 0:ℤ),← Nat.cast_mul] at hy
  rw [hp.monomial_eq ht,coeff_monomial,coeff_monomial]
  have he : idx (M+l*t 0-t 1) (m-t 0) = idx u v ↔ t = idx i j := by
    rw [idx_eq_iff]
    constructor
    · intro h
      have hl : t 0 = i := by omega
      rw [hl] at hy h
      exact exp_ext (by rw [idx_left];omega) (by rw [idx_right];omega)
    · rintro rfl
      simp only [idx_left,idx_right]
      omega
  simp only [he]

theorem tilt_hit {t : Exponent} (ht : t ∈ (tilt l m M P).support) :
    ∃ w ∈ P.support, t 1 = m-w 0 := by
  obtain ⟨d,hd,rfl⟩ := reindex_hit (P := reindex (axis 0) m 1 P) ht
  obtain ⟨w,hw,rfl⟩ := reindex_hit hd
  exact ⟨w,hw,by simp⟩

theorem tilt_height (l m M : ℕ) (P : Plane K) :
    Bound (axis 1) (tilt l m M P) m := by
  intro t ht
  obtain ⟨w,_,hw⟩ := tilt_hit ht
  rw [wt_axis,hw]
  omega

theorem tilt_low (h : x K^k ∣ P) (he : m+1 = k+n) (hn : 0 < n) (l M : ℕ) :
    Low (tilt l m M P) n := by
  intro t ht
  obtain ⟨w,hw,hv⟩ := tilt_hit ht
  have hi : k ≤ w 0 := by
    by_contra! hl
    have := x_dvd_entry h hl (w 1)
    rw [entry,idx_eta] at this
    exact mem_support_iff.mp hw this
  rw [wt_axis,hv]
  omega

theorem Trapezoid.top (hp : Trapezoid P l m M) (h : (border P).coeff M = 1) :
    (slice (tilt l m M P) m).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,slice_coeff,hp.read (Nat.zero_add _)
    (show M+0=M+l*0 by simp),entry,← border_coeff,h]

theorem Trapezoid.gap (hp : Trapezoid P l m M) {a b r : ℕ}
    (hw : Bound (inward a b) P (-(r:ℤ))) (hi : i+v = m)
    (hh : b*i+a*(M+l*i) < r+a*u) : (slice (tilt l m M P) v).coeff u = 0 := by
  rw [slice_coeff,entry]
  by_contra hn
  have ht := mem_support_iff.mpr hn
  obtain ⟨t,ht,rfl'⟩ := reindex_hit (P := reindex (axis 0) m 1 P) ht
  obtain ⟨d,hd,rfl⟩ := reindex_hit ht
  have hx := hp.left _ hd
  have hy := hp.right _ hd
  have hz := hw _ hd
  rw [wt_axis] at hx
  rw [wt_dir,mul_neg,mul_comm (d 0:ℤ),← Nat.cast_mul] at hy
  rw [idx_eq_iff,wt_axis,wt_dir,idx_left,idx_right,Int.toNat_sub',Int.toNat_natCast,Nat.cast_sub (by omega : d 0 ≤ m)] at rfl'
  have hd' : d 0 = i := by omega
  have he : d 1+u = M+l*i := by
    rw [hd'] at hy rfl'
    rw [Nat.cast_add,Nat.cast_mul,
      show (M:ℤ)+l*m-((m-(i:ℤ))*l+d 1*1) = ↑(M+l*i:ℕ)-↑(d 1) by push_cast; ring] at rfl'
    omega
  rw [wt_inward,hd',neg_le_neg_iff,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,
    Nat.cast_le] at hz
  rw [← he,mul_add] at hh
  omega

theorem tilt_y (l m k : ℕ) : tilt l m k ((y K)^k) = y K^m := by
  rw [show y K^k = monomial (idx 0 k) 1 by simp [monomial_pair],tilt,
    LinearMap.comp_apply,reindex_monomial,reindex_monomial,wt_dir]
  simp [monomial_pair,mul_comm,add_comm]

theorem Trapezoid.tilt_eqn {J : K} [CharZero K] (hp : Trapezoid P l m M)
    (hq : Trapezoid Q l n N) (he : localJac m n P Q = C J*x K^i)
    (hc : (m:ℤ)+n-i = j+1) :
    localJac (↑(M+l*m:ℕ)) (↑(N+l*n:ℕ)) (tilt l m M P) (tilt l n N Q) =
      C (-J)*x K^((↑(M+l*m:ℕ):ℤ)+↑(N+l*n:ℕ)-l-j*l-1).toNat*y K^j := by
  have hx := show axis 0 = dir 1 0 by funext i; fin_cases i <;> rfl
  have h₁ := hp.left
  have h₂ := hq.left
  rw [hx] at h₁ h₂
  have hj := reverse_source (L := 0) h₁ h₂ he (j := j) (by omega)
  rw [← hx] at hj
  have hr := hp.intermediate.reindex_bracket hq.intermediate 0 0 0
  rw [zero_add,zero_add,dir_zero] at hr
  rw [tilt,tilt,LinearMap.comp_apply,LinearMap.comp_apply,hr]
  have hs : -(y K)*jac (reindex (axis 0) m 1 P) (reindex (axis 0) n 1 Q) =
      monomial (idx j 1) (-J) := by rw [hj,monomial_pair,idx_left,idx_right,map_neg]; ring
  rw [show C (-J)*x K^((↑(M+l*m:ℕ):ℤ)+↑(N+l*n:ℕ)-l-j*l-1).toNat*y K^j =
      reindex (dir l 1) ((↑(M+l*m:ℕ):ℤ)+↑(N+l*n:ℕ)-l) 0 (monomial (idx j 1) (-J)) by
    rw [reindex_term,wt_dir,idx_left,idx_right,Nat.cast_one,one_mul,← sub_sub]
    exact mul_assoc _ _ _]
  rw [← hs]
  congr 1
  simp [weightedEuler,jac]
  ring

theorem tilt_clear (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N)
    (hz : Trapezoid Z l d e) (hm : 0 < m)
    (hi : m+d = i+n) (hj : M+e = k+N) (he : x K^(d+1) ∣ y K^k*Q-P*Z) :
    Low (y K^i*tilt l n N Q-tilt l m M P*tilt l d e Z) m := by
  have hl := tilt_low he (by omega : m+d+1 = d+1+m) hm l (M+e)
  have hy : Trapezoid (y K^k) l i k :=
    ⟨((bound_y _ _).pow _).mono (by simp [axis]),((bound_y _ _).pow _).mono (by simp)⟩
  rw [map_sub,hp.tilt_mul hz,hi,hj,hy.tilt_mul hq,tilt_y] at hl
  exact hl

theorem tilt_mark (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N)
    (hz : Trapezoid Z l d e) (hm : 0 < m)
    (hi : m+d = 1+n) (hj : M+e = k+N) (he : x K^(d+1) ∣ y K^k*Q-P*Z) :
    Mark (tilt l m M P) (tilt l n N Q) m (slice (tilt l d e Z) 0) := by
  have hl := tilt_clear hp hq hz hm hi hj he
  rw [pow_one] at hl
  have hu := tilt_height l m M P
  obtain ⟨L,hL,hv,_⟩ := extract hu hm hl
  exact ⟨hu,L,hL,hv⟩

theorem tilt_read (hp : Trapezoid P l m M) (hq : Trapezoid Q l n N)
    (hz : Trapezoid Z l d e) (hm : 0 < m)
    (hi : m+d = 2+n) (hj : M+e = k+N) (he : x K^(d+1) ∣ y K^k*Q-P*Z) :
    Mark (tilt l m M P) (tilt l n N Q) m (slice (tilt l d e Z) 1) ∧
    Mark (tilt l m M P) (y K*tilt l n N Q) m (slice (tilt l d e Z) 0) := by
  have hl := tilt_clear hp hq hz hm hi hj he
  rw [pow_two,mul_assoc] at hl
  have hu := tilt_height l m M P
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,_⟩ := extract hu hm hL
  exact ⟨⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

theorem Trapezoid.box (hp : Trapezoid P l m M) : Box P m (M+l*m) := by
  refine ⟨hp.left,?_⟩
  intro d hd
  have hx := hp.left d hd
  have hy := hp.right d hd
  rw [wt_axis] at hx
  rw [wt_dir,mul_neg] at hy
  rw [wt_axis,Nat.cast_add,Nat.cast_mul]
  linear_combination hy + (l:ℤ)*hx

end J2.Moment
