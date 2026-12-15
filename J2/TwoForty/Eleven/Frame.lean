module

public import J2.TwoForty.InnerEleven
public import J2.Eleven.Read

/-! # The angular coordinates of a trapezoid of slope two -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial Moment Residue

variable {K : Type*} [Field K] {P Q A B : Plane K} {f : Polynomial K}
    {m M n N i j h k u v : ℕ} {J : K}


/-- The monomial x^i y^j contributes at degree 4i+j-h in the parameter
and degree m-i in the angular variable. -/
def angle (m M h : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (dir 1 6) ((M:ℤ)+6*m-h) 1).comp (Moment.tilt 2 m M)

structure Window (P : Plane K) (m M h : ℕ) : Prop extends Trapezoid P 2 m M where
  low : Bound (inward 1 4) P (-(h:ℤ))

namespace Window
variable (w : Window P m M h)
include w

theorem bound : Bound (dir 1 6) (Moment.tilt 2 m M P) ((M:ℤ)+6*m-h) := by
  intro d hd
  obtain ⟨t,ht,rfl⟩ := reindex_hit (P := reindex (axis 0) m 1 P) hd
  obtain ⟨e,he,rfl⟩ := reindex_hit ht
  have hl := w.low _ he
  have hx := w.left _ he
  have hy := w.right _ he
  rw [wt_axis] at hx
  rw [wt_inward] at hl
  rw [wt_dir] at hy
  rw [wt_dir,idx_left,idx_right,wt_dir,idx_left,idx_right,wt_axis]
  omega

omit w in
theorem vertical : Bound (axis 1) (angle m M h P) m :=
  reindex_y _ (tilt_height 2 m M P)

theorem vanish (hj : j < 4*m-h) : (coeffX (angle m M h P) j).coeff 0 = 0 := by
  rw [coeffX_coeff]
  by_contra hn
  obtain ⟨d,hd,he⟩ := reindex_hit (P := Moment.tilt 2 m M P) (w := dir 1 6)
    (R := (M:ℤ)+6*m-h) (i := 1) (MvPolynomial.mem_support_iff.mpr hn)
  have hb := w.bound _ hd
  obtain ⟨t,ht,rfl⟩ := reindex_hit (P := reindex (axis 0) m 1 P) hd
  obtain ⟨e,he',rfl⟩ := reindex_hit ht
  have hx := w.left _ he'
  rw [wt_axis] at hx
  rw [idx_eq_iff] at he
  simp only [wt_dir,wt_axis,idx_left,idx_right] at he hb
  omega

theorem read (hi : i+v = m) (hj : 4*i+j = h+u) (hl : j ≤ M+2*i) :
    entry (angle m M h P) u v = entry P i j :=
  (w.bound.reindex_entry (u := u) (j := v) (i := M+2*i-j) (by omega)).trans
    (w.toTrapezoid.read (j := j) hi (by omega))

theorem top (hj : h+j ≤ M) :
    (coeffX (angle m M h P) j).coeff m = (border P).coeff (h+j) := by
  rw [coeffX_coeff,border_coeff]
  exact w.read (by omega) (by omega) (by omega)

end Window

abbrev F (P : Plane K) := angle 9 36 33 P
abbrev G (P : Plane K) := angle 12 48 44 P
abbrev L (P : Plane K) := angle 4 17 16 P
abbrev D (P : Plane K) := angle 7 30 28 P

variable [CharZero K]

theorem equation (p : Window P 9 36 33) (q : Window Q 12 48 44)
    (he : localJac 9 12 P Q = MvPolynomial.C J*x K^19) :
    localJac 3 4 (F P) (G Q) = MvPolynomial.C J*y K := by
  have hv := p.tilt_eqn q.toTrapezoid he (j := 1) (by decide)
  change localJac 54 72 _ _ = MvPolynomial.C (-J)*x K^121*y K^1 at hv
  have hx : inward (-6) (-1) = dir 1 6 := rfl
  have hb := p.bound
  have hc := q.bound
  rw [← hx] at hb hc
  have hw := reindex_inward hb hc 54 72
  rw [hv,hx] at hw
  have hz : MvPolynomial.C J*x K^121*y K =
      MvPolynomial.monomial (idx 121 1) J := by
    rw [monomial_pair,idx_left,idx_right,pow_one]
    exact mul_assoc _ _ _
  norm_num [neg_mul] at hw
  rw [hz,reindex_term,wt_dir,idx_left,idx_right] at hw
  norm_num at hw
  exact hw

omit [CharZero K] in
theorem clear {d e a b : ℕ} (p : Window P m M h) (q : Window Q n N k)
    (z : Window A d e a) (hm : 0 < m) (hi : m+d = 1+n) (hj : M+e = b+N)
    (hr : h+a = b+k) (he : x K^(d+1) ∣ y K^b*Q-P*A) :
    Low (y K*angle n N k Q-angle m M h P*angle d e a A) m := by
  have ht := tilt_clear p.toTrapezoid q.toTrapezoid z.toTrapezoid hm hi hj he
  have hy : Bound (dir 1 6) (y K^1) 6 := ((bound_y K _).pow 1).mono (by decide)
  have hh := reindex_y (w := dir 1 6) ((M:ℤ)+6*m-h+(e+6*d-a)) ht
  have hx : reindex (dir 1 6) 6 1 (y K^1) = y K := by
    rw [show y K^1 = MvPolynomial.monomial (idx 0 1) 1 by rw [monomial_pair]; simp,
      reindex_term]
    norm_num [wt_idx]
  have hl : (M:ℤ)+6*m-h+(e+6*d-a) = 6+(N+6*n-k) := by omega
  rw [map_sub,p.bound.reindex_mul z.bound,hl,hy.reindex_mul q.bound,hx] at hh
  exact hh

omit [CharZero K] in
theorem Window.product (w : Window P m M h) (t : Window Q n N k) :
    Window (P*Q) (m+n) (M+N) (h+k) ∧
    angle (m+n) (M+N) (h+k) (P*Q) = angle m M h P*angle n N k Q := by
  refine ⟨⟨w.mul t.toTrapezoid,by rw [Nat.cast_add,neg_add]; exact w.low.mul t.low⟩,?_⟩
  rw [angle,LinearMap.comp_apply,w.tilt_mul t.toTrapezoid,
    show (↑(M+N:ℕ):ℤ)+6*↑(m+n:ℕ)-↑(h+k:ℕ) = M+6*(m:ℤ)-h+(N+6*(n:ℤ)-k) by omega,
    w.bound.reindex_mul t.bound]
  rfl

end J2.TwoForty.AtEleven
