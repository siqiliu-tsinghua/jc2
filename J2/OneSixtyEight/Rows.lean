module

public import J2.Check.Face
public import J2.OneSixtyEight.Input

/-! # Extracting the terminal bracket and the first eight quotient coefficients -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneSixtyEight.Seven
open Check

def pt := slots 0 14 1 2
def qt := slots 16 21 1 2
def zt := slots 32 14 1 2

def system : System := fun i j =>
  if 2*i+j = 35 ∧ ¬(17 = i ∧ 1 = j) then localRow 8 12 pt qt i j
  else if i < 8 ∧ 7 ≤ j ∧ 2*i+j = 28 then
    pairRow (qt i (j-7)) (1,1) 1 ++ convolution pt zt (-1) i j
  else []

structure Frame {K : Type*} [Field K] (σ : ℕ → K) : Prop where
  solution : Solution σ system
  first : value σ (label 0) = 1
  second : value σ (label 16) = 1
  last : value σ (label 7) ≠ 0

variable {K : Type*} [Field K] {P Q Z R : Plane K} {f : Polynomial K} {J u : K} {σ : ℕ → K} {d : ℕ}

def vector (P Q Z : Plane K) (u : K) (i : ℕ) :=
  if i < 16 then u^2*entry P i (14-2*i)
  else if i < 32 then u^3*entry Q (i-16) (21-2*(i-16))
  else u*entry Z (i-32) (14-2*(i-32))

structure Actual (P Q Z : Plane K) (u : K) (σ : ℕ → K) : Prop where
  p : OnFace σ P 0 14 1 2 (u^2)
  q : OnFace σ Q 16 21 1 2 (u^3)
  z : OnFace σ Z 32 14 1 2 u

theorem actual (t : Tie P Q 2 3 7 1 2) (h : Quotient P Q Z d) (u : K) :
    Actual P Q Z u (fun k => vector P Q Z u (decode k)) := by
  refine ⟨⟨t.first,?_⟩,⟨t.second,?_⟩,⟨h.wt,?_⟩⟩
  · intro i j hj
    rw [value_label _ (by omega),Nat.zero_add,vector,ite_eq_left (by omega),
      show 14-2*i=j by omega]
  · intro i j hj
    rw [value_label _ (by omega),vector,ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,show 21-2*i=j by omega]
  · intro i j hj
    rw [value_label _ (by omega),vector,ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.add_sub_cancel_left,show 14-2*i=j by omega]

theorem Actual.solution (a : Actual P Q Z u σ)
    (h : Quotient P Q Z d) (he : localJac 8 12 P Q = C J*x K^17) : Solution σ system := by
  intro i j
  unfold system
  split
  · rename_i ht
    rw [pt,qt,a.p.bracket a.q (by omega),he,
      show y K*(C J*x K^17) = C J*(x K^17*y K^1) by ring,
      entry_monomial,ite_eq_right ht.2,mul_zero]
  split
  · rename_i ht
    have hy : entry Q i (j-7) = entry (P*Z) i j := by
      have ht' := x_dvd_entry h.relation ht.1 j
      rw [entry_sub,sub_eq_zero] at ht'
      rw [← ht',← slice_coeff,← slice_coeff,← Moment.slice_y Q 7 (j-7),
        Nat.sub_add_cancel ht.2.1]
    have hadd (p q : Row) : rowValue σ (p++q) = rowValue σ p+rowValue σ q :=
      by simp [rowValue]
    rw [hadd,pt,qt,zt,row_pair,← scalar,a.q.slot (by omega),a.p.mul a.z (by omega),hy]
    simp only [value_one]
    push_cast
    ring
  · rfl

theorem Actual.last (a : Actual P Q Z u σ)
    (he : localJac 8 12 P Q = C J*x K^17) (hn : J ≠ 0) (hu : u ≠ 0) :
    value σ (label 7) ≠ 0 := by
  have hh := a.p.bracket a.q (by decide : 2*17+1*1 ≤ 14+21) 8 12
  rw [he,show y K*(C J*x K^17) = C J*(x K^17*y K^1) by ring,entry_monomial,
    ite_eq_left ⟨rfl,rfl⟩] at hh
  rw [← pt,← qt,show localRow 8 12 pt qt 17 1 = [(label 7,label 26,1)] by decide +kernel] at hh
  intro hz
  simp [rowValue,hz,hu,hn] at hh

open Polynomial in
theorem realize_of [CharZero K] [IsAlgClosed K] (hm : f.Monic) (hr : f.rootMultiplicity 0 = 7)
    (h₁ : border P = f^2) (h₂ : border Q = f^3) (htie : Tie P Q 2 3 7 1 2)
    (heq : localJac 8 12 P Q = MvPolynomial.C J*x K^17) (hj : J ≠ 0)
    (h' : Quotient P Q Z d) :
    ∃ u : K, ∃ σ, u ≠ 0 ∧ Actual P Q Z u σ ∧ Frame σ := by
  obtain ⟨g,hg,hn⟩ := order_factor hm.ne_zero 0
  rw [hr,map_zero,sub_zero] at hg
  let u := (g.eval 0)⁻¹
  have hu := inv_ne_zero hn
  have a := actual htie h' u
  refine ⟨u,_,hu,a,a.solution h' heq,?_,?_,a.last heq hj hu⟩
  · rw [a.p.read 0 14 rfl,entry,← border_coeff,h₁,hg,mul_pow,← pow_mul,
      coeff_X_pow_mul _ 14 0,coeff_zero_eq_eval_zero,Polynomial.eval_pow,← mul_pow,inv_mul_cancel₀ hn,one_pow]
  · rw [a.q.read 0 21 rfl,entry,← border_coeff,h₂,hg,mul_pow,← pow_mul,
      coeff_X_pow_mul _ 21 0,coeff_zero_eq_eval_zero,Polynomial.eval_pow,← mul_pow,inv_mul_cancel₀ hn,one_pow]

theorem realize [CharZero K] [IsAlgClosed K] (h : Data P Q R f J) (h' : Quotient P Q Z d) :
    ∃ u : K, ∃ σ, u ≠ 0 ∧ Actual P Q Z u σ ∧ Frame σ :=
  realize_of h.monic h.root h.first h.second h.tie h.equation h.jn h'

end J2.OneSixtyEight.Seven
