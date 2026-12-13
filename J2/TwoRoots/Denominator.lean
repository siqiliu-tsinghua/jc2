module

public import J2.TwoRoots.Eval
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # Two coprime charts and reduction to a horizontal line -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {U V P : Plane K} {f g : RatPlane K}
  {p q : Polynomial K}

def Clears (U : Plane K) (f : RatPlane K) : Prop :=
  ∃ (n : ℕ) (P : Plane K), embed K U ^ n * f = embed K P

namespace Clears

theorem of_poly (U P : Plane K) : Clears U (embed K P) := ⟨0,P,by simp⟩

theorem mul (h : Clears U f) (k : Clears U g) : Clears U (f*g) := by
  obtain ⟨n,P,hp⟩ := h
  obtain ⟨m,Q,hq⟩ := k
  exact ⟨n+m,P*Q,by rw [pow_add,mul_mul_mul_comm,hp,hq,map_mul]⟩

theorem add (h : Clears U f) (k : Clears U g) : Clears U (f+g) := by
  obtain ⟨n,P,hp⟩ := h
  obtain ⟨m,Q,hq⟩ := k
  refine ⟨n+m,U^m*P+U^n*Q,?_⟩
  rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← hp,← hq]; ring

theorem div (h : Clears U f) (hu : embed K U ≠ 0) (i : ℕ) :
    Clears U (f / embed K U ^ i) := by
  obtain ⟨n,P,hp⟩ := h
  exact ⟨n+i,P,by rw [pow_add,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hu),hp]⟩

theorem subst (h : Clears U f) (k : Clears U g) (P : Plane K) :
    Clears U (atPair (base K) f g P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [at_C]; exact of_poly _ _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ i ih =>
    rw [map_mul]
    apply ih.mul
    fin_cases i
    · simpa [← show x K = X 0 from rfl] using h
    · simpa [← show y K = X 1 from rfl] using k

theorem glue (h : Clears U f) (k : Clears V f) (hc : IsCoprime U V) :
    ∃ P : Plane K, embed K P = f := by
  obtain ⟨n,P,hp⟩ := h
  obtain ⟨m,Q,hq⟩ := k
  obtain ⟨A,B,he⟩ := hc.pow (m := n) (n := m)
  refine ⟨A*P+B*Q,?_⟩
  rw [map_add,map_mul,map_mul,← hp,← hq,← mul_assoc,← mul_assoc,← add_mul,
    ← map_pow,← map_pow,← map_mul,← map_mul,← map_add,he,map_one,one_mul]

end Clears

/-- A representation with powers of U in the denominator and prescribed
value on the line X = 0. -/
def Reduces (U : Plane K) (f : RatPlane K) (p : Polynomial K) : Prop :=
  ∃ (n : ℕ) (P : Plane K), embed K U ^ n * f = embed K P ∧ border P = border U ^ n * p

namespace Reduces

theorem of_poly (U P : Plane K) : Reduces U (embed K P) (border P) :=
  ⟨0,P,by simp⟩

theorem clears (h : Reduces U f p) : Clears U f := by
  obtain ⟨n,P,hp,_⟩ := h
  exact ⟨n,P,hp⟩

theorem value (h : Reduces U (embed K P) p) (hu : border U ≠ 0) : border P = p := by
  obtain ⟨n,A,ha,he⟩ := h
  rw [← map_pow,← map_mul] at ha
  rw [← inj K ha,map_mul,map_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hu) he

theorem mul (h : Reduces U f p) (k : Reduces U g q) : Reduces U (f*g) (p*q) := by
  obtain ⟨n,A,ha,hA⟩ := h
  obtain ⟨m,B,hb,hB⟩ := k
  exact ⟨n+m,A*B,by rw [pow_add,mul_mul_mul_comm,ha,hb,map_mul],
    by rw [map_mul,hA,hB,pow_add,mul_mul_mul_comm]⟩

theorem add (h : Reduces U f p) (k : Reduces U g q) : Reduces U (f+g) (p+q) := by
  obtain ⟨n,A,ha,hA⟩ := h
  obtain ⟨m,B,hb,hB⟩ := k
  refine ⟨n+m,U^m*A+U^n*B,?_,?_⟩
  · rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb]; ring
  · rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,hA,hB]; ring

theorem subst (h : Reduces U f 0) (k : Reduces U g q) (P : Plane K) :
    Reduces U (atPair (base K) f g P) ((border P).comp q) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [at_C,border_C,Polynomial.C_comp,← border_C]
    exact of_poly _ _
  | add _ _ hp hq =>
    rw [map_add,map_add,Polynomial.add_comp]
    exact hp.add hq
  | mul_X _ i ih =>
    rw [map_mul,map_mul,Polynomial.mul_comp]
    apply ih.mul
    fin_cases i
    · simpa [← show x K = X 0 from rfl] using h
    · simpa [← show y K = X 1 from rfl] using k

end Reduces
end J2.TwoRoots
