module

public import J2.Mixed

/-! # The last rising edge and the lower bound on its endpoint -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {r s A B M g : ℕ}
  {u v : ℤ}

/-- The endpoint and the mixed weight of a nontrivial ascending face.
The face is recorded on P, so all its weights and exponents are scaled by r. -/
structure Rising (P : Plane K) (r M B : ℕ) (u v : ℤ) : Prop where
  up : 0 < u
  vp : 0 < v
  top : Top (mixed u v) P (r*(u*B-v*M))
  height : Top (axis 1) (face (mixed u v) (r*(u*B-v*M)) P) (↑(r*B : ℕ))
  wide : Wide (face (mixed u v) (r*(u*B-v*M)) P)

theorem Centered.rising (h : Centered P Q r s A B M) [CharZero K] :
    ∃ u v, Rising P r M B u v := by
  have hp := h.minimal.horizontal h.left
  have hn : ¬Bound (-axis 0) P (-(↑(r*M : ℕ))) := by
    obtain ⟨n,_,hm⟩ := h.minimal.keller.axis_term h.minimal.bad 1
    intro h'
    have hh := h' _ hm
    rw [wt_neg,wt_axis,Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)] at hh
    have := Nat.mul_pos h.data.left_pos (h.pos.trans h.heavy)
    omega
  obtain ⟨u,v,hu,hv,hb,m,hm,hlt⟩ := hp.bound.next h.lower.bound hn
  have he : u * (↑(r*B : ℕ)) + v * (-(↑(r*M : ℕ))) = r*(u*B-v*M) := by
    push_cast
    ring
  have ht := h.lower.to_blend hb
  obtain ⟨n,hn,hen⟩ := h.lower.realized
  obtain ⟨hn',hwn⟩ := mem_face_iff.mp hn
  have hnew : n ∈ (face (mixed u v) (r*(u*B-v*M)) P).support := by
    apply mem_face_iff.mpr
    exact ⟨hn',by rw [mixed,wt_blend,hwn,hen,he]⟩
  rw [he] at ht hm
  refine ⟨u,v,hu,hv,ht,?_,m,hm,n,hnew,?_⟩
  · exact top_of_mem (fun i hi => hp.bound i (mem_face_iff.mp hi).1) hnew hwn
  · exact fun hmn => hlt.ne (by rw [hmn,hen])

variable [CharZero K]

/-- At a sufficiently steep mixed slope all maximizing terms are pure Y. -/
theorem MinBad.intercept (h : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s) :
    ∃ t : ℕ, 0 < t ∧ idx 0 (r*t) ∈ P.support := by
  obtain ⟨t,ht,hp,_⟩ := h.common hd
    (by simp : 0 < mixed 1 (P.totalDegree : ℤ) 1)
  obtain ⟨m,hm,he⟩ := hp.realized
  rw [wt_mixed,one_mul] at he
  have hdeg := degree_mem hm
  rw [degree_pair] at hdeg
  have hpos : 0 < (r:ℤ)*t := by exact_mod_cast Nat.mul_pos hd.left_pos ht
  have hzero : m 0 = 0 := by
    by_contra hn
    have hh := le_mul_of_one_le_right (Int.natCast_nonneg P.totalDegree)
      (show (1:ℤ) ≤ m 0 by omega)
    omega
  rw [hzero,Nat.cast_zero,mul_zero,sub_zero,← Nat.cast_mul] at he
  have h₁ := (Nat.cast_injective (R := ℤ)) he
  exact ⟨t,ht,by rw [← hzero,← h₁,idx_eta]; exact hm⟩

theorem MinBad.mixed_lower (h : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s)
    (hu : 0 < u) {D : ℤ} (hp : Bound (mixed u v) P (r*D)) : u ≤ D := by
  obtain ⟨t,ht,hm⟩ := h.intercept hd
  have hh := hp _ hm
  rw [wt_mixed,idx_left,idx_right,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_mul,
    mul_left_comm] at hh
  have hr : (0:ℤ) < r := Nat.cast_pos.mpr hd.left_pos
  exact (le_mul_of_one_le_right hu.le (show (1:ℤ) ≤ t by omega)).trans
    (le_of_mul_le_mul_left hh hr)

theorem slope_lt (hv : 0 < v) (hm : B < M) (hd : 0 < u*B-v*M) : v < u := by
  by_contra! h
  have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg B)
  have := mul_lt_mul_of_pos_left (show (B:ℤ) < M by omega) hv
  omega

theorem Rising.endpoint (h : Rising P r M B u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) (hm : B < M) :
    ∃ i j : ℕ, 2 ≤ j ∧ j < B ∧ M*j = B*i ∧ u*(j:ℤ) - v*i = u-v := by
  have hd := hk.mixed_lower data h.up h.top.bound
  have hp := h.up.trans_le hd
  have hr : 0 < (r:ℤ) := Nat.cast_pos.mpr data.left_pos
  have hv := h.vp
  have hl := slope_lt hv hm hp
  have haux := hk.keller.aux h.top (mul_pos hr hp) (by rw [mixed_zero,mixed_one]; omega)
  obtain ⟨i,j,hj,he,he'⟩ := mixed_endpoint hv hl (homogeneous_face _ _ _) (mul_pos hr hp)
    h.wide h.height haux
  have hh : (u-v)*B = (u*B-v*M)*j := by
    apply mul_left_cancel₀ hr.ne'
    rw [Nat.cast_mul] at he'
    linear_combination he'
  have hb : 0 < B := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at hp
    have := mul_nonneg hv.le (Int.natCast_nonneg M)
    omega
  have hlt : (j:ℤ) < B := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← hh]
    exact mul_lt_mul_of_pos_right (by omega) (by omega : (0:ℤ) < B)
  have hmul : (M:ℤ)*j = (B:ℤ)*i := by
    apply mul_left_cancel₀ hv.ne'
    linear_combination hh + (B:ℤ)*he
  exact ⟨i,j,hj,by omega,by exact_mod_cast hmul,he⟩

theorem endpoint_nine {i j : ℕ} (hm : B < M) (hj : 2 ≤ j) (hb : j < B)
    (he : M*j = B*i) : 9 ≤ M+B := by
  by_cases h : 4 ≤ B
  · omega
  have h3 : B = 3 := by omega
  have h2 : j = 2 := by omega
  rw [h3,h2] at he
  omega

theorem Centered.nine (h : Centered P Q r s A B M) : 9 ≤ A+B := by
  obtain ⟨_,_,he⟩ := h.rising
  obtain ⟨i,j,hj,hb,heq,_⟩ := he.endpoint h.minimal h.data h.heavy
  exact (endpoint_nine h.heavy hj hb heq).trans (Nat.add_le_add_right h.le _)

end J2
