module

public import J2.TwoForty.Fifteen.Spectra

/-! # One discriminant bound for the three sectors -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open GD
variable [CharZero K]

/-- If the discriminant exceeded both bounds, its translated derivative would force
the term in the cubic leading coefficient to dominate the entire variance identity. -/
theorem degree_limit (h : Angle A D J) (hb : B.natDegree ≤ A.natDegree+r)
    (hp : slopeNum A N*W = -quartic A B J u L a c)
    (hv : 2*A*derivative W-5*derivative A*W-3*D*slopeNum A N = quadratic A B J u L)
    (hn : A.natDegree ≤ n)
    (hc : 4*A.natDegree+4*r+2 ≤ A.natDegree+D.natDegree+2*n)
    (hs : 2*A.natDegree+2*r+2 ≤ D.natDegree+A.natDegree+n) :
    N.natDegree ≤ n := by
  by_contra! hh
  have he : theta 1 1 N A = X*slopeNum A N := by
    rw [theta_eq,slopeNum]; push_cast; ring
  have hx := theta_degree (m := 1) (n := 1)
    (show N ≠ 0 by intro h₀; simp [h₀] at hh) h.na (by omega)
  have ht : theta 1 1 N A * W = -X*quartic A B J u L a c := by
    rw [he,mul_assoc,hp,mul_neg,neg_mul]
  have hw : W.natDegree < D.natDegree+N.natDegree := by
    by_cases hw : W = 0
    · rw [hw,natDegree_zero];omega
    have hq : (-X*quartic A B J u L a c).natDegree ≤ 4*A.natDegree+4*r+2 := by
      unfold quartic
      compute_degree
      omega
    rw [← ht,natDegree_mul hx.1 hw,hx.2] at hq
    omega
  have eq : 3*D*theta 1 1 N A = theta 2 5 W A-X*quadratic A B J u L := by
    rw [he,theta_eq]
    push_cast
    linear_combination -X*hv
  have hq : (X*quadratic A B J u L).natDegree ≤ 2*A.natDegree+2*r+2 := by
    unfold quadratic
    compute_degree
    omega
  have hlt : (3*D*theta 1 1 N A).natDegree < D.natDegree+N.natDegree+A.natDegree := by
    rw [eq]
    exact (natDegree_sub_le ..).trans_lt (max_lt ((theta_le ..).trans_lt (by omega)) (by omega))
  rw [natDegree_mul (mul_ne_zero (by norm_num) h.nb) hx.1,natDegree_mul
    (show (3:Polynomial K) ≠ 0 by norm_num) h.nb,hx.2] at hlt
  omega

theorem Spectrum.degree (h : Spectrum A B T D E F G J u L a c)
    (hr : Allowed r) (ha : A.natDegree = (5-r)*2) (hb : B.natDegree ≤ (5-r)*2 + r) :
    (delta A B T).natDegree ≤ if r = 1 then 9 else 10 := by
  have hd := h.angle.db
  apply degree_limit (r := r) h.angle (by omega) h.product h.variance <;>
    rcases hr with rfl|rfl|rfl <;> norm_num at * <;> omega

variable {P Q : Plane K}

theorem Rows.discriminant (h : Rows r P Q J u L a c) :
    (delta (border P) (coeffX P 1) (coeffX P 2)).natDegree ≤ if r = 1 then 9 else 10 :=
  h.spectrum.degree h.allowed h.small.degree (by simpa using h.small.bound (i := 1))

theorem Rows.middle (h : Rows r P Q J u L a c) : (coeffX P 1).natDegree = 10-r := by
  have hd := h.discriminant
  have ha := h.small.degree
  have ht : (coeffX P 2).natDegree = 10 := Discriminant.degree h.small.box.right h.small.high
  have hn : coeffX P 2 ≠ 0 := by intro hz; rw [hz,natDegree_zero] at ht;omega
  have he : 4*border P*coeffX P 2 = delta (border P) (coeffX P 1) (coeffX P 2) + coeffX P 1^2 :=
    (sub_add_cancel _ _).symm
  have hb := h.small.bound (i := 1)
  have hh := natDegree_add_le (delta (border P) (coeffX P 1) (coeffX P 2)) (coeffX P 1^2)
  have hm := h.spectrum.angle.na
  rw [← he,natDegree_mul (mul_ne_zero (by norm_num) hm) hn,natDegree_mul
    (show (4:Polynomial K) ≠ 0 by norm_num) hm,natDegree_pow] at hh
  rcases h.allowed with rfl|rfl|rfl <;> norm_num at * <;> omega

theorem Rows.model (h : Rows 0 P Q J u L a c) :
    ∃ (A D : Polynomial K) (j b d v : K), Model 10 15 A D j b d v := by
  have hs := h.spectrum
  have ha : (border P).natDegree = 10 := h.small.degree
  have hd : (border Q).natDegree = 15 := h.big.degree
  obtain ⟨j,b,d,v,hv⟩ := hs.angle.necessary (h.middle.trans ha.symm)
    ((Discriminant.degree h.small.box.right h.small.high).trans ha.symm).le
    (by rw [ha];exact h.discriminant) hs.value hs.one hs.two
  exact ⟨_,_,_,_,_,_,hs.angle.model ha hd hv⟩

end J2.TwoForty.Fifteen
