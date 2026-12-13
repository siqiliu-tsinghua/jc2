module

public import J2.Parabolic.Shift

/-! # The two conjugate quadruple roots in the (36,9) column -/

@[expose] public section
noncomputable section
namespace J2.Parabolic
open MvPolynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {n : ℕ} {a t z : K}

theorem parity (h : Bound (mixed 9 2) P (9*(n:ℤ))) :
    Congruent (reindex (mixed 9 2) (9*n) 1 P) 2 (9*n) := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have ht := h e he
  rw [wt_mixed] at ht
  rw [idx_left,idx_right,wt_mixed,Nat.ModEq]
  omega

theorem high (hb : Bound (mixed 9 2) P (9*(n:ℤ))) (h : P.totalDegree = n*45) :
    Level (dir 1 11) (reindex (mixed 9 2) (9*n) 1 P) (9*n) := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have ht := degree_mem he
  rw [degree_pair,h] at ht
  rw [wt_dir,idx_left,idx_right,dir_one,wt_mixed]
  have hu := hb e he
  rw [wt_mixed] at hu
  omega

structure Piece (P : Plane K) (e : ℕ) (a t : K) : Prop extends Close P e a t where
  bound : Bound ordinary P (↑(9*e:ℕ))

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 45 2 3 36 9 9 2 9 7 4) :
    ∃ U V : Plane K, ∃ a t J : K, a ≠ 0 ∧ J ≠ 0 ∧ Piece U 2 a t ∧ Piece V 3 a t ∧
      localJac 18 27 U V = C J*x K^38 := by
  obtain ⟨a,ha,hm⟩ := h.col_lift
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  let U := reindex (mixed 9 2) 18 1 P
  let V := reindex (mixed 9 2) 27 1 Q
  have hP : Bound (mixed 9 2) P 18 := h.leading_left.bound
  have hQ : Bound (mixed 9 2) Q 27 := h.leading_right.bound
  have hs : AxisData 18 27 7 38 U V (Polynomial.C p*col H^2)
      (Polynomial.C q*col H^3) (-((2:ℤ):K)*J) := by
    refine ⟨?_,?_,mul_ne_zero (Polynomial.C_ne_zero.mpr hp) (pow_ne_zero _ h.col_ne),
      mul_ne_zero (Polynomial.C_ne_zero.mpr hq) (pow_ne_zero _ h.col_ne),by decide,?_,?_,
      by decide,by decide,by intro r h₁ h₂; omega,
      mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by decide))) hJ,column_source hP hQ hj⟩
    · unfold U
      rw [hP.border_reindex]
      change col (face (mixed (↑(9:ℕ)) (↑(2:ℕ))) (↑(2*9:ℕ)) P) = _
      rw [hf,map_mul,map_pow,col_C]
    · unfold V
      rw [hQ.border_reindex]
      change col (face (mixed (↑(9:ℕ)) (↑(2:ℕ))) (↑(3*9:ℕ)) Q) = _
      rw [hg,map_mul,map_pow,col_C]
    · rw [Polynomial.natDegree_C_mul hp,Polynomial.natDegree_pow,h.col_degree]
    · exact scaled_pow_mixed (z := a) h.col_ne hp (by decide) (by omega) (by rw [hm,h.col_degree]; decide)
  obtain ⟨t,hU,hV⟩ := close (parity (n := 2) hP) (parity (n := 3) hQ) (h.col_chart_at hm)
  obtain ⟨A,B,hh,⟨hu,hv⟩,h₁,h₂⟩ := hs.lower_keep (l := 11)
    (R := fun F G => Close F 2 a t ∧ Close G 3 a t)
    (by decide) (high (n := 2) hP h.degrees.left) ⟨hU,hV⟩ (by
      intro F G l w hl hi hw
      have hw' := hi.1.parity.pure_shift hw (by decide)
      exact ⟨hi.1.shift hl hw',hi.2.shift hl hw'⟩)
  exact ⟨A,B,a,t,_,ha,hh.jn,⟨hu,h₁⟩,⟨hv,h₂⟩,hh.equation⟩

end J2.Parabolic
