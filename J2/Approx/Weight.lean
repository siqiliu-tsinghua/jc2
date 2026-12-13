module

public import J2.Approx.Root

/-!
# First rows at a cluster

If P agrees with S² up to X-order q, the first side of S cannot
occur before both the first side of P and slope q/m. At an earlier
side the square of the initial polynomial would agree with a pure
power in every degree at least m.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P S T : Plane K} {m a b q u v : ℕ}

theorem x_order_le {d : Exponent} (h : x K^q ∣ P) (hd : d ∈ P.support) : q ≤ d 0 := by
  by_contra! hh
  have he := x_dvd_entry h hh (d 1)
  rw [entry,idx_eta] at he
  exact mem_support_iff.mp hd he

theorem Starts.mono_before (hp : Starts P m)
    (h : Bound (inward a b) P (-((a:ℤ)*m))) (hu : 0 < u)
    (lt : u*b < v*a) : MonoAt (front P m u v) 0 m := by
  apply monoAt_of_unique (support_nonempty.mp ⟨_,hp.base⟩)
  intro d hd
  have hl := h d (mem_face_iff.mp hd).1
  rw [wt_inward,neg_le_neg_iff] at hl
  have he : a*m ≤ b*d 0 + a*d 1 := by exact_mod_cast hl
  have hy := inward_term_le hu hd
  have hv : v*d 0 = u*(m-d 1) := by rw [Nat.mul_sub,← inward_term hd]; omega
  have hz : m = d 1 := by
    by_contra hn
    have h₁ := Nat.mul_lt_mul_of_pos_right lt (show 0 < m-d 1 by omega)
    have h₂ : a*(m-d 1) ≤ b*d 0 := by rw [Nat.mul_sub]; omega
    have h₃ := Nat.mul_le_mul_left v h₂
    rw [mul_comm u,mul_assoc b,← hv,mul_assoc v,mul_left_comm b] at h₁
    omega
  have hv' : 0 < v := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  rw [hz,Nat.sub_self,mul_zero] at hv
  exact exp_ext (by rw [idx_left]; exact (mul_eq_zero.mp hv).resolve_left hv'.ne')
    (by rw [idx_right,hz])

open Polynomial in
theorem low_square [CharZero K] {f g : Polynomial K} (hd : f.natDegree = m)
    (hl : (f^2-g^2).natDegree < m) : f = g ∨ f = -g := by
  by_contra hn
  have ha : f-g ≠ 0 := sub_ne_zero.mpr fun h => hn (.inl h)
  have hb : f+g ≠ 0 := fun h => hn (.inr (eq_neg_of_add_eq_zero_left h))
  rw [sq_sub_sq,natDegree_mul hb ha] at hl
  have hu := natDegree_add_le (f+g) (f-g)
  rw [show f+g+(f-g) = Polynomial.C 2*f by rw [map_ofNat]; ring,
    natDegree_C_mul (by norm_num : (2:K) ≠ 0),hd] at hu
  omega

theorem low_front (h : x K^q ∣ P) (ht : u*m < v*q) (hm : 0 < m) :
    (col (front P (2*m) u v)).natDegree < m := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hm (by decide : 0 < 1))
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hn
  have hx := Nat.mul_le_mul_left v (x_order_le h (mem_face_iff.mp hd).1)
  have hy := Nat.mul_le_mul_left u (show m ≤ d 1 by omega)
  have hh := inward_term hd
  rw [two_mul,mul_add] at hh
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Starts.square_bound (hs : Starts S m) (hp : Starts P (2*m)) (hm : 0 < m)
    (h : Bound (inward a b) P (-((a:ℤ)*↑(2*m:ℕ))))
    (hd : x K^q ∣ P-S^2) (ht : a*m ≤ b*q) (hq : 0 < q) :
    Bound (inward a b) S (-((a:ℤ)*m)) := by
  obtain ⟨u,v,hu,hv,_,hs',hsw⟩ := Residue.slope hs hm hq
  by_cases hi : a*v ≤ b*u
  · exact Residue.weaken hs' hv hi
  have hl : u*b < v*a := by rw [mul_comm u,mul_comm v]; omega
  have ht' : u*m < v*q := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    have hh := Nat.mul_lt_mul_of_pos_right hl hm
    rw [mul_comm u,mul_assoc,mul_assoc] at hh
    rw [mul_left_comm b v]
    exact hh.trans_le (Nat.mul_le_mul_left _ ht)
  have hw := (hsw ht').2
  obtain ⟨α,hα,he⟩ := hp.mono_before h hu hl
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq α (by decide : 0 < 2)
  have zn : z ≠ 0 := fun hn => hα (by rw [← hz,hn]; simp)
  have hf := low_front hd ht' hm
  have hx : front S m u v ^ 2 = front (S^2) (2*m) u v := by
    unfold front
    rw [← hs'.face_pow]
    congr 2
    push_cast
    ring
  rw [front,map_sub] at hf
  change (col (front P (2*m) u v - front (S^2) (2*m) u v)).natDegree < m at hf
  rw [← hx,he,pow_zero,one_mul,map_sub,map_pow,map_mul,col_C,map_pow,col_y] at hf
  have hy : Polynomial.C α * Polynomial.X^(2*m) = (Polynomial.C z * Polynomial.X^m)^2 := by
    rw [mul_pow,← map_pow,hz,← pow_mul,mul_comm m 2]
  rw [hy] at hf
  have hz' := low_square (f := Polynomial.C z * Polynomial.X^m)
    (by rw [Polynomial.natDegree_C_mul zn,Polynomial.natDegree_X_pow]) hf
  exfalso
  apply hw.not_mono (i := 0) (j := m)
  rcases hz' with hh|hh
  · exact col_pure_mono (homogeneous_face _ _ _) hv zn hh.symm
  · exact col_pure_mono (homogeneous_face _ _ _) hv (neg_ne_zero.mpr zn)
      (by rw [map_neg,neg_mul,hh,neg_neg])

end J2
