module

public import J2.Crossing.PowerColumn
public import J2.Double.Input

/-! # The denominator-two edge of (56,84)

In the column coordinates, the old exponent (i,j) becomes (7r+2i−7j,j).
The total degree is fixed modulo two. The allowed shifts preserve it,
so after the turn the local equation can be divided by the common Y.
-/

@[expose] public section
noncomputable section
namespace J2.Double.Even

variable {K : Type*} [Field K] {P Q H : Plane K} {z p : K} {n : ℕ} {f : Polynomial K}

structure Strip (P : Plane K) (n : ℕ) : Prop where
  low : Bound (inward 2 1) P (-(2*(n:ℤ)))
  parity : Congruent P 2 (7*n)

theorem Strip.shift (h : Strip P n) {l : ℕ} (hl : 2 ≤ l) (hz : z = 0 ∨ l ≡ 1 [MOD 2]) :
    Strip (subst (x K) (shiftY l z) P) n :=
  ⟨h.low.subst (bound_x _ _) (bound_shiftY (by rw [inward_zero,inward_one]; omega) z),
    h.parity.shift hz⟩

theorem strip (h : Bound (mixed 7 2) P (7*(n:ℤ))) :
    Strip (reindex (mixed 7 2) (7*n) 1 P) n := by
  constructor
  · intro d hd
    obtain ⟨e,he,rfl⟩ := reindex_hit hd
    have ht := h e he
    rw [wt_mixed] at ht
    rw [wt_inward,idx_left,idx_right,wt_mixed]
    omega
  · intro d hd
    obtain ⟨e,he,rfl⟩ := reindex_hit hd
    have ht := h e he
    rw [wt_mixed] at ht
    rw [idx_left,idx_right,wt_mixed,Nat.ModEq]
    omega

theorem high (hb : Bound (mixed 7 2) P (7*(n:ℤ))) (h : P.totalDegree = n*28) :
    Level (dir 1 9) (reindex (mixed 7 2) (7*n) 1 P) (7*n) := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have ht := degree_mem he
  rw [degree_pair,h] at ht
  rw [wt_dir,idx_left,idx_right,dir_one,wt_mixed]
  have hu := hb e he
  rw [wt_mixed] at hu
  omega

theorem Strip.compress (h : Strip P n) (hp : Bound ordinary P (↑(7*n : ℕ))) :
    Level (dir 1 4) (deflateY 2 (turn (↑(7*n : ℕ)) P)) (n*3) := by
  have ht := turn_level (γ := 2) (m := 6*n) hp h.low
    (by intro i j h₁ h₂; norm_num at *; omega)
  have hf := deflate_level ht (fun _ hd => h.parity.turn hp hd)
  exact hf.mono (by rw [dir_one,dir_one]; omega)

open Polynomial in
theorem Strip.border (h : Strip P n) (hp : Bound ordinary P (↑(7*n : ℕ))) (hn : p ≠ 0)
    (hd : f.natDegree = 7) (hb : border P = C p*f^n)
    (he : f.reverse = expand K 2 (contract 2 f.reverse)) :
    border (deflateY 2 (turn (↑(7*n : ℕ)) P)) = C p*(contract 2 f.reverse)^n := by
  apply border_deflate (by decide) (fun _ ht => h.parity.turn hp ht)
  rw [mul_comm 7 n,turned_power (n := n) (d := 7) (by rw [mul_comm n]; exact hp) hn hd hb,
    map_mul,map_pow,expand_C,← he]

variable [CharZero K] [IsAlgClosed K]

theorem mark (h : Branch P Q H z 28 2 3 21 7 7 2 7 5 2) :
    Mark (Polynomial.contract 2 (col H).reverse) 3 2 := by
  have ht : (col H).rootMultiplicity 0 = 1 := by
    obtain ⟨h₁,h₂⟩ := h.col_zero
    omega
  obtain ⟨w,hw,hw'⟩ := h.col_mark
  have hm := reverse_mark h.col_ne h.col_degree ht hw hw'
  have he := h.rev_col
  rw [he] at hm
  have hn : Polynomial.contract 2 (col H).reverse ≠ 0 :=
    fun hz => hm.ne (by rw [hz,map_zero])
  have hd := hm.degree
  rw [Polynomial.natDegree_expand] at hd
  have hc := hm.at_zero
  rw [Polynomial.expand_eq_comp_X_pow,Polynomial.eval_comp,Polynomial.eval_X_pow,zero_pow
    (by decide : 2 ≠ 0)] at hc
  obtain ⟨a,ha⟩ := hm.marked
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz,Polynomial.rootMultiplicity_eq_zero (show ¬Polynomial.IsRoot _ (0:K) from hm.at_zero)] at ha
    contradiction
  rw [Polynomial.expand_eq_comp_X_pow,order_comp_pow hn ha' (by decide)] at ha
  exact ⟨hn,by omega,hc,_,ha⟩

open MvPolynomial

theorem input (h : Branch P Q H z 28 2 3 21 7 7 2 7 5 2) :
    ∃ U V : Plane K, ∃ f : Polynomial K, ∃ J : K, Pair 7 3 4 30 1 2 U V f J := by
  have ht : (col H).rootMultiplicity 0 = 1 := by
    obtain ⟨h₁,h₂⟩ := h.col_zero
    omega
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  let U := reindex (mixed 7 2) 14 1 P
  let V := reindex (mixed 7 2) 21 1 Q
  have hP : Bound (mixed 7 2) P 14 := h.leading_left.bound
  have hQ : Bound (mixed 7 2) Q 21 := h.leading_right.bound
  have hs : AxisData 14 21 5 30 U V (Polynomial.C p*col H^2)
      (Polynomial.C q*col H^3) (-((2:ℤ):K)*J) := by
    refine ⟨?_,?_,mul_ne_zero (Polynomial.C_ne_zero.mpr hp) (pow_ne_zero _ h.col_ne),
      mul_ne_zero (Polynomial.C_ne_zero.mpr hq) (pow_ne_zero _ h.col_ne),by decide,?_,?_,
      by decide,by decide,by intro a h₁ h₂; omega,
      mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by decide))) hJ,column_source hP hQ hj⟩
    · rw [show U = _ from rfl,hP.border_reindex]
      change col (face (mixed (↑(7:ℕ)) (↑(2:ℕ))) (↑(2*7:ℕ)) P) = _
      rw [hf,map_mul,map_pow,col_C]
    · rw [show V = _ from rfl,hQ.border_reindex]
      change col (face (mixed (↑(7:ℕ)) (↑(2:ℕ))) (↑(3*7:ℕ)) Q) = _
      rw [hg,map_mul,map_pow,col_C]
    · rw [Polynomial.natDegree_C_mul hp,Polynomial.natDegree_pow,h.col_degree]
    · exact scaled_pow_mixed (z := 0) h.col_ne hp (by decide) (by omega) (by rw [ht,h.col_degree]; decide)
  obtain ⟨A,B,hh,⟨ha,hb⟩,h₁,h₂⟩ := hs.lower_keep (l := 9) (R := fun F G => Strip F 2 ∧ Strip G 3)
    (by decide) (high (n := 2) hP h.degrees.left)
    ⟨strip (n := 2) hP,strip (n := 3) hQ⟩ (by
      intro F G l w hl hv hw
      have hw' := hv.1.parity.pure_shift hw (by decide)
      exact ⟨hv.1.shift hl hw',hv.2.shift hl hw'⟩)
  have hh' := turn_source_pow (m := 3) h₁ h₂ hh.equation (by decide)
  have he := source_deflate (v := 2) (j := 1) (by decide) (fun _ hd => ha.parity.turn h₁ hd)
    (fun _ hd => hb.parity.turn h₂ hd) hh'
  exact normalize (by decide) (mark h) hp hq
    (div_ne_zero (neg_ne_zero.mpr hh.jn) (by norm_num))
    (ha.compress h₁) (hb.compress h₂)
    (ha.border h₁ hp h.col_degree hh.first h.rev_col)
    (hb.border h₂ hq h.col_degree hh.second h.rev_col) he

end J2.Double.Even
