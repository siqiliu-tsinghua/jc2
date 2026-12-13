module

public import J2.OneSixtyFive.Frame

/-! # Realizing the normalized equations from a sevenfold center -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive.Seven
open Check

variable {K : Type*} [Field K] {P Q A B R : Plane K} {J u v : K} {f : Polynomial K}
  {s h : ℕ} {σ : ℕ → K}

def index (P : Plane K) (h : ℕ) (u v : K) (n : ℕ) :=
  u*v^(n%16)*entry P (n%16) ((h+n/16-5*(n%16))/2)

def vector (P Q A B : Plane K) (u v : K) (n : ℕ) :=
  if n < 48 then index P 42 (u^3) v n
  else if n < 96 then index Q 70 (u^5) v (n-48)
  else if n < 144 then index A 26 u v (n-96)
  else index B 40 (u^2) v (n-144)

theorem as_strip {z : ℕ → K} (hp : Bound (inward 2 5) P (-(h:ℤ))) (hn : h ≤ 70)
    (hs : s ≤ 144) (he : ∀ n < 48, z (s+n) = index P h u v n) :
    Strip (fun k => z (decode k)) P s h u v := by
  refine ⟨hp,fun i j hl hu => ?_⟩
  let n := 16*(5*i+2*j-h)+i
  have hlt : n < 48 := by unfold n; omega
  have hm : n%16 = i := by unfold n; omega
  have hd : (h+n/16-5*i)/2 = j := by unfold n; omega
  rw [tag,add_assoc,value_label _ (show s+n < 512 by omega),he n hlt,index,hm,hd]

structure Actual (P Q A B : Plane K) (u v : K) (σ : ℕ → K) : Prop where
  p : Strip σ P 0 42 (u^3) v
  q : Strip σ Q 48 70 (u^5) v
  a : Strip σ A 96 26 u v
  b : Strip σ B 144 40 (u^2) v

theorem actual {m n : ℕ} (t : Tie P Q 3 5 7 2 5) (h : QuotientPair P Q A B m n) (u v : K) :
    Actual P Q A B u v (fun k => vector P Q A B u v (decode k)) := by
  constructor
  · apply as_strip t.first (by decide) (by decide)
    intro n hn
    simp [vector,hn]
  · apply as_strip t.second (by decide) (by decide)
    intro n hn
    simp [vector,show ¬48+n < 48 by omega,show 48+n < 96 by omega]
  · apply as_strip h.wa (by decide) (by decide)
    intro n hn
    simp [vector,show ¬96+n < 48 by omega,show ¬96+n < 96 by omega,show 96+n < 144 by omega]
  · apply as_strip h.wb (by decide) (by decide)
    intro n hn
    simp [vector,show ¬144+n < 48 by omega,show ¬144+n < 96 by omega,show ¬144+n < 144 by omega]

open Polynomial in
theorem border_terms [CharZero K] (hm : f.Monic) (hdg : f.natDegree = 9) (hc : ∃ S, Clock 2 3 f S 1)
    (hr : f.rootMultiplicity 0 = 7)
    (h₁ : border P = f^3) (h₂ : border Q = f^5) :
    ∃ q : K, q ≠ 0 ∧ entry P 0 21 = q^3 ∧ entry Q 0 35 = q^5 ∧ entry P 0 22 ≠ 0 := by
  obtain ⟨S,hS⟩ := hc
  obtain ⟨p,q,hp,hq,he⟩ := shape hS hm hdg hr
  let g := X^2+C p*X+C q
  have hg : g.eval 0 = q := by simp [g]
  have hd : (derivative g).eval 0 = p := by simp [g,derivative_mul]
  have ha : f^3 = X^21*g^3 := by rw [he,mul_pow,← pow_mul]
  have hb : f^5 = X^35*g^5 := by rw [he,mul_pow,← pow_mul]
  refine ⟨q,hq,?_,?_,?_⟩
  · rw [entry,← border_coeff,h₁,ha,coeff_X_pow_mul _ 21 0,
      coeff_zero_eq_eval_zero,eval_pow,hg]
  · rw [entry,← border_coeff,h₂,hb,coeff_X_pow_mul _ 35 0,
      coeff_zero_eq_eval_zero,eval_pow,hg]
  · rw [entry,← border_coeff,h₁,ha,coeff_X_pow_mul _ 21 1]
    have ht : (derivative (g^3)).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero,derivative_pow]
      simp [hg,hd,hp,hq]
    simpa [coeff_derivative] using ht

theorem normalize [IsAlgClosed K] (u a : K) :
    ∃ v : K, v ≠ 0 ∧ (u^3*v^2*a = 0 ∨ u^3*v^2*a = 1) := by
  by_cases h : u^3*a = 0
  · exact ⟨1,one_ne_zero,Or.inl (by simpa using h)⟩
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (u^3*a)⁻¹ (by decide : 0 < 2)
  refine ⟨v,fun hz => inv_ne_zero h (by rw [← hv,hz]; simp),.inr ?_⟩
  rw [hv,mul_right_comm,mul_inv_cancel₀ h]

theorem leading_frame [CharZero K] [IsAlgClosed K] {m n : ℕ} {q : K}
    (hn : q ≠ 0) (hp : entry P 0 21 = q^3) (hq : entry Q 0 35 = q^5)
    (htie : Tie P Q 3 5 7 2 5) (heq : localJac 9 15 P Q = MvPolynomial.C J*x K^22)
    (hj : J ≠ 0) (h' : QuotientPair P Q A B m n) :
    ∃ u v : K, ∃ σ : ℕ → K, u ≠ 0 ∧ v ≠ 0 ∧ Actual P Q A B u v σ ∧ LeadingFrame σ := by
  obtain ⟨v,hv,he⟩ := normalize q⁻¹ (entry P 2 16)
  have hh := actual htie h' q⁻¹ v
  refine ⟨_,_,_,inv_ne_zero hn,hv,hh,as_solution hh.p hh.q hh.a hh.b h' heq,
    ?_,?_,?_,last hh.p hh.q heq hj (inv_ne_zero hn) hv⟩
  · rw [hh.p.read 0 21 (by decide) (by decide),hp,pow_zero,mul_one,← mul_pow,inv_mul_cancel₀ hn,one_pow]
  · rw [hh.q.read 0 35 (by decide) (by decide),hq,pow_zero,mul_one,← mul_pow,inv_mul_cancel₀ hn,one_pow]
  · rw [hh.p.read 2 16 (by decide) (by decide)]
    exact he

theorem realize_of [CharZero K] [IsAlgClosed K] (hm : f.Monic) (hdg : f.natDegree = 9) (hc : ∃ S, Clock 2 3 f S 1)
    (hr : f.rootMultiplicity 0 = 7)
    (h₁ : border P = f^3) (h₂ : border Q = f^5) (htie : Tie P Q 3 5 7 2 5)
    (heq : localJac 9 15 P Q = MvPolynomial.C J*x K^22) (hj : J ≠ 0)
    (h' : Quotients P Q A B) :
    ∃ u v : K, ∃ σ : ℕ → K, u ≠ 0 ∧ v ≠ 0 ∧ Actual P Q A B u v σ ∧ Frame σ := by
  obtain ⟨q,hn,hp,hq,ht⟩ := border_terms hm hdg hc hr h₁ h₂
  obtain ⟨u,v,σ,hu,hv,hh,hf⟩ := leading_frame hn hp hq htie heq hj h'
  refine ⟨u,v,σ,hu,hv,hh,hf,?_⟩
  rw [hh.p.read 0 22 (by decide) (by decide)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) ht

theorem realize [CharZero K] [IsAlgClosed K] (h : Data P Q R f J) (h' : Quotients P Q A B) :
    ∃ u v : K, ∃ σ : ℕ → K, u ≠ 0 ∧ v ≠ 0 ∧ Actual P Q A B u v σ ∧ Frame σ :=
  realize_of h.monic h.deg h.clock h.root h.first h.second h.seven h.equation h.jn h'

theorem Actual.moments (t : Actual P Q A B u v σ) (h : Frame σ) (ha : entry A 4 4 = 0)
    (hb : entry A 4 3*entry B 8 1 = entry A 5 1*entry B 7 3) : Solution σ extra := by
  apply h.extra
  · rw [t.a.read 4 4 (by decide) (by decide),ha,mul_zero]
  rw [t.a.read 4 3 (by decide) (by decide),t.b.read 8 1 (by decide) (by decide),
    t.a.read 5 1 (by decide) (by decide),t.b.read 7 3 (by decide) (by decide)]
  linear_combination u^3*v^12*hb

end J2.OneSixtyFive.Seven
