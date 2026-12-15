module

public import J2.SevenPair.Correction

/-! # The three actual layers at a point of the pair -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}
variable {σ τ : ℕ → K}
open OneSixtyFive.Seven Check

open MvPolynomial

theorem record (t : Tie P Q 3 5 7 2 5) (ha : Bound (inward 2 5) A (-26))
    (hb : Bound (inward 2 5) B (-40)) (u v : K) :
    Actual P Q A B u v (fun k => vector P Q A B u v (decode k)) := by
  constructor
  · apply as_strip t.first (by decide) (by decide)
    intro n hn
    simp [vector,hn]
  · apply as_strip t.second (by decide) (by decide)
    intro n hn
    simp [vector,show ¬48+n < 48 by omega,show 48+n < 96 by omega]
  · apply as_strip ha (by decide) (by decide)
    intro n hn
    simp [vector,show ¬96+n < 48 by omega,show ¬96+n < 96 by omega,show 96+n < 144 by omega]
  · apply as_strip hb (by decide) (by decide)
    intro n hn
    simp [vector,show ¬144+n < 48 by omega,show ¬144+n < 96 by omega,show ¬144+n < 144 by omega]

theorem solution (hp : Strip σ P 0 42 (u^3) v) (hq : Strip σ Q 48 70 (u^5) v)
    (ha : Strip σ A 96 26 u v) (hb : Strip σ B 144 40 (u^2) v)
    (h₁ : ∀ i j : ℕ, i < 6 → 6 ≤ j → 5*i+2*j ≤ 98 → entry (P^2) i (j-6) = entry (Q*A) i j)
    (h₂ : ∀ i j : ℕ, i < 9 → 6 ≤ j → 5*i+2*j ≤ 84 → entry Q i (j-6) = entry (P*B) i j)
    (he : localJac 9 15 P Q = C J*x K^22) :
    Solution σ system := by
  intro i j
  unfold system
  split
  · rename_i ht
    rw [hp.bracket hq ht.2.1,he,show y K*(C J*x K^22) = C J*(x K^22*y K^1) by ring,
      entry_monomial,ite_eq_right ht.2.2,mul_zero]
  split
  · rename_i ht
    rw [row_append,pt,qt,atab,hp.mul hp (by omega),hq.mul ha (by omega),← pow_two P,
      h₁ i j ht.1 ht.2.1 ht.2.2.2]
    push_cast
    ring
  split
  · rename_i ht
    rw [row_append,pt,btab,row_pair,← OneSixtyFive.Seven.get,qt,hq.slot (by omega),hp.mul hb (by omega),
      h₂ i j ht.1 ht.2.1 ht.2.2.2]
    simp only [value_one]
    push_cast
    ring
  · rfl

theorem source (hp : Strip σ P 0 42 (u^3) v) (hq : Strip σ Q 48 70 (u^5) v)
    (he : localJac 9 15 P Q = C J*x K^22) :
    value σ (tag 0 42 8 1)*value σ (tag 48 70 14 0) = -u^8*v^22*J := by
  have hh := hp.bracket hq (by decide : 5*22+2*1 ≤ 114)
  rw [he,show y K*(C J*x K^22) = C J*(x K^22*y K^1) by ring,entry_monomial,ite_eq_left ⟨rfl,rfl⟩] at hh
  rw [show localRow 9 15 pt qt 22 1 = [(tag 0 42 8 1,tag 48 70 14 0,-1)] from by decide +kernel] at hh
  simp [rowValue] at hh
  linear_combination -hh

structure Site (P Q A B : Plane K) (a v J : K) (σ : ℕ → K) : Prop where
  head : a ≠ 0
  nz : v ≠ 0
  rows : Actual P Q A B a⁻¹ v σ
  leading : LeadingFrame σ
  law : value σ (tag 0 42 8 1)*value σ (tag 48 70 14 0) = -(a⁻¹)^8*v^22*J

theorem Cleared.site [CharZero K] [IsAlgClosed K] (c : Cleared P Q A B)
    (h : Pair P Q f J) (d : Linear f a) (e : EndPoint z ε) :
    ∃ v σ, Site (center z P) (center z Q) (atPoint z ε A) (atPoint z ε B) (ε*(z+a)) v J σ := by
  have hn : ε*(z+a) ≠ 0 := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using d.left
    simpa using d.right
  have hh (k : ℕ) (R : Plane K) (hr : border R = f^k) :
      entry (center z R) 0 (7*k) = (ε*(z+a))^k := by
    have hf : coeffX R 0 = TwoTwentyEight.span K^(7*k)*(Polynomial.X+Polynomial.C a)^k := by
      rw [show coeffX R 0 = border R from by ext; rw [coeffX_coeff,border_coeff]; rfl,hr,
        d.factor,mul_pow,pow_mul]
    rw [e.value hf,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,pow_mul,e.seven,mul_pow]
  have t := h.tie e
  have ht := c.local_bounds h e
  let l := ε*(z+a)
  obtain ⟨v,hv,he⟩ := normalize l⁻¹ (entry (center z P) 2 16)
  have r := record t (at_bound (k := 26) ht.1 ε) (at_bound (k := 40) ht.2 ε) l⁻¹ v
  have h₁ (i j : ℕ) (hi : i < 6) (hj : 6 ≤ j) (hu : 5*i+2*j ≤ 98) :
      entry (center z P^2) i (j-6) = entry (center z Q*atPoint z ε A) i j := by
    rw [← map_pow]
    exact at_quotient (k := 84) e c.divA (by rw [map_pow]; exact t.first.pow 2) hi hj hu
  have h₂ (i j : ℕ) (hi : i < 9) (hj : 6 ≤ j) (hu : 5*i+2*j ≤ 84) :
      entry (center z Q) i (j-6) = entry (center z P*atPoint z ε B) i j :=
    at_quotient (k := 70) e c.divB t.second hi hj hu
  refine ⟨v,_,hn,hv,r,⟨solution r.p r.q r.a r.b h₁ h₂ (h.centered z),?_,?_,?_,
    last r.p r.q (h.centered z) h.jn (inv_ne_zero hn) hv⟩,source r.p r.q (h.centered z)⟩
  · rw [r.p.read 0 21 (by decide) (by decide),hh 3 P h.first,pow_zero,mul_one,← mul_pow,
      show l⁻¹*(ε*(z+a)) = 1 from inv_mul_cancel₀ hn,one_pow]
  · rw [r.q.read 0 35 (by decide) (by decide),hh 5 Q h.second,pow_zero,mul_one,← mul_pow,
      show l⁻¹*(ε*(z+a)) = 1 from inv_mul_cancel₀ hn,one_pow]
  · rw [r.p.read 2 16 (by decide) (by decide)]
    exact he

end J2.SevenPair
