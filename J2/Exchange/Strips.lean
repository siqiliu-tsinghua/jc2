module

public import J2.Exchange.Highest
public import J2.Exchange.Scale

/-! # The angular equations, with the first exponent retained as a variable -/

@[expose] public section
noncomputable section
namespace J2.Exchange
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {L M E F : ℤ} {i j k : ℕ}

abbrev angle (L : ℤ) (P : Plane K) := reindex outer L 0 P

theorem angle_x (K : Type*) [Field K] : angle 3 (x K) = y K := by
  rw [angle,show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
  norm_num [wt_dir,outer]

theorem angle_y (K : Type*) [Field K] : angle 3 (y K) = x K^2 := by
  rw [angle,show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
  norm_num [wt_dir,outer]

theorem angle_entry (hp : Bound outer P L) (he : (i:ℤ)+3*j+k = L) :
    entry (angle L P) i j = entry P j k := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,angle,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have iff' : idx (L-((d 0:ℤ)*3+d 1*1)).toNat (d 0) = idx i j ↔ d = idx j k := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [iff']

theorem angle_hit (hp : Bound outer P L) (h : (coeffX (angle L P) i).coeff j ≠ 0) :
    (i:ℤ)+3*j ≤ L := by
  rw [coeffX_coeff] at h
  obtain ⟨d,hd,he⟩ := reindex_hit (mem_support_iff.mpr h)
  have hh := hp d hd
  simp only [idx_eq_iff,wt_dir,outer] at he hh
  omega

def lateral (E : ℤ) (P : Plane K) := (E:Plane K)*P-y K*pderiv 1 P

theorem angle_radial (hp : Bound outer P L) (E : ℤ) :
    angle L (radial E P) = lateral E (angle L P) := by
  rw [radial,angle,map_sub,reindex_int_mul,lateral,reindex_partial]
  have he := (bound_x K outer).reindex_mul (hp.partial 0) 0
  rw [add_sub_cancel] at he
  rw [he]
  exact congrArg (fun T => (E:Plane K)*angle L P-T*reindex outer (L-outer 0) 0 (pderiv 0 P))
    (angle_x K)

def cross (E F R S : ℤ) (P Q : Plane K) :=
  lateral E P*radial S Q - radial R P*lateral F Q

theorem angle_bracket (hp : Bound outer P L) (hq : Bound outer Q M) (E F : ℤ) :
    angle (L+M) (y K*localJac E F P Q) =
      cross E F (-3*E+L) (-3*F+M) (angle L P) (angle M Q) := by
  have he : y K*localJac E F P Q =
      radial E P * (((-3*F:ℤ):Plane K)*Q+weightedEuler outer Q) -
      (((-3*E:ℤ):Plane K)*P+weightedEuler outer P)*radial F Q := by
    simp only [weightedEuler,localJac,radial,outer,dir_zero,dir_one,Int.cast_mul,
      Int.cast_neg,Int.cast_ofNat,Int.cast_one]
    ring
  rw [he,angle,map_sub,(hp.radial E).reindex_mul (hq.external _),
    (hp.external _).reindex_mul (hq.radial F),← hp.reindex_external,
    ← hq.reindex_external,cross,← angle_radial hp,← angle_radial hq]

theorem coeffX_lateral (E : ℤ) (P : Plane K) (i : ℕ) :
    coeffX (lateral E P) i =
      (E:Polynomial K)*coeffX P i-Polynomial.X*Polynomial.derivative (coeffX P i) := by
  rw [lateral,coeffX_sub,← @vertical_X K _,coeffX_vertical_mul,coeffX_dy,
    ← map_intCast (C : K →+* Plane K),← vertical_C,coeffX_vertical_mul,map_intCast]

end J2.Exchange
