module

public import J2.LongSeventeen.Cubic
public import J2.SeventeenLink.Read

/-! # Finite preparations on the lower side of the seventeenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V B R W H T G : Plane K} {z b v J : K} {f F : K[X]} {i j m k : ℕ} {M : ℕ → ℕ → K}

structure Samples (P Q : Plane K) (M : ℕ → ℕ → K) : Prop where
  values : Seventeen.Values P Q M
  read : ∀ i j, LongSeventeen.Read P (y K^j*Q) i (M i j)

omit [CharZero K] [IsAlgClosed K] in
private theorem reduce_precision (p : Piece P Q B R 48 160) : Piece P Q B R 48 100 := by
  obtain ⟨A,L,Z,T,hc,hp,hq⟩ := p.data
  refine ⟨p.monic,p.low,A,L,x K^60*Z,x K^60*T,hc,?_,?_⟩
  · rw [← mul_assoc,← pow_add]; exact hp
  rw [← mul_assoc (x K^100),← pow_add]
  exact hq

theorem samples (t : Seventeen.Marked 24 P Q f J) : ∃ M, Samples P Q M := by
  obtain ⟨B,R,hr,hb⟩ := prepared (by rw [t.first]; exact t.monic.pow _)
    (show (border P).natDegree = 48 by rw [t.first,natDegree_pow,t.degree])
    (by decide) (by decide : 0 < 160) Q
  choose W hw using fun j : ℕ => hr.multiply (by decide) (y K^j)
  exact ⟨fun i j => entry (W j) i 47,fun _ hi j => t.value (reduce_precision (hw j)) hb hi,
    fun _ j => ⟨B,W j,hw j,hb,rfl⟩⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Samples.unique (h : Samples P Q M) (t : Seventeen.Marked 24 P Q f J)
    (hi : i < 160) (p : AtIndex P (y K^j*Q) 48 160 i v) :
    M i j = v := by
  obtain ⟨B,R,hR,hB,hr⟩ := h.read i j
  obtain ⟨D,S,hS,he⟩ := p
  have hd : border D = border P :=
    hS.border_of_degree (by decide) (by rw [t.first]; exact t.monic.pow _)
      (by rw [t.first,natDegree_pow,t.degree]) (one_ne_zero (α := K)) (by simp)
  have hh := x_dvd_entry (hR.unique hS (hB.trans hd.symm)) hi 47
  rw [entry_sub,sub_eq_zero] at hh
  exact hr.symm.trans (hh.trans he)

open LongSeventeen Seventeen in
theorem Samples.impossible (h : Samples P Q M) (t : Seventeen.Marked 24 P Q f J)
    (l : LongSeventeen.Ninth M) : False := by
  obtain ⟨f',g,s,p⟩ := t.site
  have hc := LongSeventeen.constraint_of_row p (h.read 9) t h.values l
  obtain ⟨T,b⟩ := LongSeventeen.tail t
  have he := row_entry (d := 34) (k := 0) (i := 1) (j := 1+34) p.p rfl
  rw [h.values.quiet p l.quiet,coeff_zero,zero_row t b 1] at he
  norm_num [convolution,Finset.sum_range_succ] at he
  have ht : T.coeff 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) b.unit)
    linear_combination -he
  obtain ⟨D,B,G,hd⟩ := LongSeventeen.decompose t b hc ht
  obtain ⟨D',B',G',hv⟩ := hd.cubic
  exact hv.impossible

end J2.Bridge360
