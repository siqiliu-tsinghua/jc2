module

public import J2.TwinQuint.Certificate
public import J2.TwinQuint.Leading

/-! # Excluding two quintuple centers at degree 330 -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue Check Rows

variable {K : Type*} [Field K] [CharZero K]
    {A B R S L W N : K[X]} {j s u g : K} {σ : ℕ → K}

namespace Elim

theorem equations (h : Holds σ db17) (hp : Zeroes σ base) (t : Holds σ db40)
    (hq : Zeroes σ extra) : Zeroes σ constraints := by
  have hz : Zeroes σ [] := by simp [Zeroes]
  exact (((((((hz.cons (vanish22 t hq)).cons (vanish20 t hq)).cons
    (vanish18 t hq)).cons (vanish16 t hq)).cons (vanish13 h hp)).cons
      (vanish11 h hp)).cons (vanish9 h hp)).cons (vanish7 h hp)

theorem obstruction (h : Zeroes σ constraints) (hn : Check.eval σ num30 ≠ 0) : False := by
  have he := congrArg (Check.eval σ) checked
  rw [Check.eval_add,eval_times,value_one,Check.eval_mul,h.grouped,add_zero,Int.cast_neg,
    Int.cast_natCast,mul_one] at he
  have hc : (Elim.multiple : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  exact mul_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero hn hn) he

end Elim

open Elim

theorem impossible (h : Frame A B R S s u (-1) g j) (hr : R.coeff 1 = 0)
    (ha : A.Monic) (hb : B.Monic) : False := by
  obtain ⟨L,W,hl,hd,hw,he⟩ := root ha h.degA
  have hz := not_square h.jn h.angle hd he
  have hp := power_bound ha hb h.degA h.degB h.jn h.angle
  obtain ⟨hn,hh⟩ := tail hl hd hw hb h.degB hp he
  obtain ⟨σ,t⟩ := exists_recorded h hd hw hn
  have hbase := t.base_zero h hr ha hl hd he
  have hs := sourceFacts hbase
  obtain ⟨ht,hb'⟩ := cut (squareFacts hs hbase)
  have hm := t.leading hw hz ht
  have hμ : W.coeff 4 ≠ 0 := by rw [← t.coeff 4 le_rfl];exact hm
  have hq := t.extra_zero hμ hh
  have hj : Holds σ joined := (quotientFacts ht hq hm).append hb'
  exact obstruction (equations hs hbase (tailFacts hj hq) hq) (numerator hb' hm)

theorem branch [IsAlgClosed K] {P Q H₀ : Plane K} {z : K}
    (h : Branch P Q H₀ z 66 2 5 55 11 11 2 11 9 5) : False := by
  obtain ⟨_,_,_,_,pair⟩ := five h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hm⟩ := move pair
  obtain ⟨_,_,_,hf⟩ := hm.frame
  obtain ⟨_,_,_,_,_,_,_,h',hr,ha,hb⟩ := hf.normal
  exact impossible h' hr ha hb

end J2.TwinQuint
