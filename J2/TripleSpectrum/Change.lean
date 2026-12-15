module

public import J2.TripleSpectrum.Point

/-! # Transport of the spectral identity under a translation of the Laurent variable -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

open GD

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {p q R₀ S₀ : K[X]} {f : ℕ → K}

def turn (D L : K[X]) (k : ℕ) (p : K[X]) : K[X] := D^k*p.comp (X*L)

def fixed (D : K[X]) (k : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (k+1), C (p.coeff i)*X^i*D^(k-i)

theorem agrees_sum {ι : Type*} {s : Finset ι} {f g : ι → K[X]}
    (h : ∀ i ∈ s, Agree n (f i) (g i)) : Agree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Agree
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

theorem turned (h : Agree 10 p q) (D L : K[X]) (k : ℕ) :
    Agree 10 (turn D L k p) (turn D L k q) := by
  obtain ⟨g,hg⟩ := h
  unfold turn Agree
  rw [← mul_sub,← sub_comp,hg,mul_comp,pow_comp,X_comp,mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

namespace Change
variable (h : Change D L)
include h

theorem degree (p : K[X]) (k : ℕ) : (fixed D k p).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  have hw := Nat.mul_le_mul_left (k-i) h.linear
  have hy := natDegree_mul_le (p := C (p.coeff i)) (q := X^i)
  rw [natDegree_C,natDegree_X_pow] at hy
  omega

theorem term (c : K) (p : K[X]) (hi : i ≤ k) :
    Agree 10 (D^k*(C c*(X*L)^i*p^(k-i))) (C c*X^i*(D*p)^(k-i)) := by
  rw [show D^k*(C c*(X*L)^i*p^(k-i)) = (D*L)^i*(C c*X^i*(D*p)^(k-i)) by
    rw [mul_pow,mul_pow,mul_pow]
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hi,pow_add]
    ring]
  simpa only [one_pow,one_mul] using (h.inverse.pow i).mul (Agree.refl (C c*X^i*(D*p)^(k-i)))

theorem evaluated (hp : p.natDegree ≤ k) : Agree 10 (turn D L k p) (fixed D k p) := by
  unfold turn fixed
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := k+1) (by omega)]
  rw [sum_comp,Finset.mul_sum]
  apply agrees_sum
  intro i hi
  rw [mul_comp,C_comp,pow_comp,X_comp]
  simpa only [one_pow,mul_one] using h.term (p.coeff i) 1 (k := k)
    (show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem spectrum (H : Plane K) (z : K) (f : ℕ → K) :
    Agree 10 (turn D L 9 (point z (series H f 9)))
      (∑ i ∈ Finset.range 9, C (f i)*X^i*(turn D L 1 (point z H))^(9-i)) := by
  unfold turn series
  rw [map_sum,sum_comp,Finset.mul_sum,pow_one]
  apply agrees_sum
  intro i hi
  rw [wave,map_mul,map_mul,map_pow,map_pow,point_C,point_x,mul_comp,mul_comp,C_comp,pow_comp,
    X_comp,pow_comp,← mul_assoc (C _)]
  exact h.term _ _ (Finset.mem_range.mp hi).le

theorem value (hp : p.eval 0 = 1) (k : ℕ) : (turn D L k p).eval 0 = 1 := by
  simp [turn,hp,h.unit]

theorem transform (g : Expansion U V H F T f) (z : K) :
    let R := turn D L 1 (point z H)
    Agree 10 (turn D L 5 (point z V)*R^4)
      ((∑ i ∈ Finset.range 9, C (f i)*X^i*R^(9-i))+X^9*C (T.eval z)) := by
  have hh := turned (point_agree g.relation z) D L 9
  have ht := h.inverse.pow 9
  have hx : Agree 10 (D^9*((X*L)^9*C (T.eval z))) (X^9*C (T.eval z)) := by
    rw [show D^9*((X*L)^9*C (T.eval z)) = (D*L)^9*(X^9*C (T.eval z)) by
      rw [mul_pow,mul_pow]; ring]
    simpa only [one_pow,one_mul] using ht.mul (Agree.refl (X^9*C (T.eval z)))
  simp only [turn,map_sub,map_mul,map_pow,sub_comp,mul_comp,pow_comp,point_vertical,
    point_x,X_comp,C_comp,mul_sub] at hh
  unfold Agree at hh
  rw [sub_sub] at hh
  refine Agree.trans ?_ ((h.spectrum H z f).add hx)
  unfold turn Agree
  convert hh using 2
  ring

end Change

end J2.TripleSpectrum
