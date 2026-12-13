module

public import J2.Crossing.Descent

/-! # Primitive integer slopes -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {r s M B g : ℕ}
  {u v a b c : ℤ} {w z : Weight}

theorem reduce_pair (hu : 0 < u) (hv : 0 < v) :
    ∃ (i j : ℕ) (c : ℤ), 0 < i ∧ 0 < j ∧ 0 < c ∧ Nat.Coprime i j ∧
      u = c*i ∧ v = c*j := by
  let m := u.toNat
  let n := v.toNat
  let d := m.gcd n
  have hm : 0 < m := by unfold m; omega
  have hn : 0 < n := by unfold n; omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have he : d*(m/d) = m := (mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left m n))
  have hf : d*(n/d) = n := (mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right m n))
  refine ⟨m/d,n/d,d,?_,?_,by omega,Nat.coprime_div_gcd_div_gcd hd,?_,?_⟩
  · exact Nat.pos_of_ne_zero fun h => hm.ne (by rw [← he,h,mul_zero])
  · exact Nat.pos_of_ne_zero fun h => hn.ne (by rw [← hf,h,mul_zero])
  · rw [← Nat.cast_mul,he,show (m:ℤ) = u from Int.toNat_of_nonneg hu.le]
  · rw [← Nat.cast_mul,hf,show (n:ℤ) = v from Int.toNat_of_nonneg hv.le]

theorem rescale_face (hc : c ≠ 0) (hw : ∀ m, wt w m = c * wt z m)
    (he : a = c*b) (P : Plane K) : face w a P = face z b P := by
  ext m
  simp only [coeff_face,hw,he,mul_right_inj' hc]

theorem Bound.rescale (h : Bound w P a) (hc : 0 < c)
    (hw : ∀ m, wt w m = c * wt z m) (he : a = c*b) : Bound z P b := by
  intro m hm
  have hh := h m hm
  rw [hw,he] at hh
  exact le_of_mul_le_mul_left hh hc

theorem Top.rescale (h : Top w P a) (hc : 0 < c)
    (hw : ∀ m, wt w m = c * wt z m) (he : a = c*b) : Top z P b :=
  ⟨h.bound.rescale hc hw he,by rw [← rescale_face hc.ne' hw he]; exact h.ne⟩

theorem Crossing.primitive (h : Crossing P r M B u v) :
    ∃ i j : ℕ, Nat.Coprime i j ∧ Crossing P r M B i j := by
  obtain ⟨i,j,c,hi,hj,hc,hcop,he,hf⟩ := reduce_pair h.up h.vp
  have hw : ∀ m, wt (mixed u v) m = c * wt (mixed i j) m := by
    intro m
    rw [wt_mixed,wt_mixed,he,hf]
    ring
  have hz : (r:ℤ)*(u*B-v*M) = c*(r*((i:ℤ)*B-(j:ℤ)*M)) := by rw [he,hf]; ring
  have hh := rescale_face hc.ne' hw hz P
  refine ⟨i,j,hcop,⟨⟨by omega,by omega,h.top.rescale hc hw hz,?_,?_⟩,h.above,?_⟩⟩
  · rw [← hh]; exact h.height
  · rw [← hh]; exact h.wide
  · rw [← hh]; exact h.start

theorem primitive_step {i j p q : ℕ} (hcop : Nat.Coprime i j) (hi : 0 < i)
    (he : (i:ℤ)*q - j*p = (i:ℤ)*B - j*M) (hp : p ≤ M) (hq : q ≤ B) :
    ∃ n : ℕ, M = p+i*n ∧ B = q+j*n := by
  have heq : (i:ℤ)*(B-q : ℕ) = j*(M-p : ℕ) := by
    rw [Nat.cast_sub hq,Nat.cast_sub hp]
    linear_combination -he
  have e : i*(B-q) = j*(M-p) := by exact_mod_cast heq
  obtain ⟨n,hn⟩ := hcop.dvd_of_dvd_mul_left (show i ∣ j*(M-p) from ⟨B-q,e.symm⟩)
  have h₀ : B-q = j*n := Nat.mul_left_cancel hi (by rw [e,hn]; ring)
  exact ⟨n,by omega,by omega⟩

theorem Crossing.dvd [CharZero K] {i j : ℕ} (h : Crossing P r M B i j)
    (hk : MinBad P Q) (data : DegreeData P.totalDegree Q.totalDegree g r s)
    (hcop : Nat.Coprime i j) :
    (i*B-j*M) ∣ M-B := by
  obtain ⟨x,y,hy,_,he,hf⟩ := h.endpoint hk data h.above
  have hi : 0 < i := by exact_mod_cast h.up
  have hx : 1 ≤ x := by
    by_contra! hz
    have := Nat.mul_pos (Nat.zero_lt_of_lt h.above) (by omega : 0 < y)
    rw [Nat.eq_zero_of_le_zero (show x ≤ 0 by omega),mul_zero] at he
    omega
  obtain ⟨n,hx',hy'⟩ := primitive_step (M := x) (B := y) (p := 1) (q := 1)
    hcop hi (by simpa using hf.symm) hx (by omega)
  rw [hy',hx'] at he
  have h₁ : M + j*M*n = B + i*B*n := by
    simpa only [mul_add,mul_one,mul_left_comm,mul_assoc,mul_comm] using he
  exact ⟨n,by rw [Nat.sub_mul]; omega⟩

end J2
