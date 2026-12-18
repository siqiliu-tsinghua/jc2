module

public import J2.Seven360.Fourth.Chosen

/-! # Paired moment polynomials at the quadratic exterior -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


def block (Z : Plane K) (z b c : K) (i j : ℕ) :=
  Diagonal.series (2*i+1) fun k => observed Z z b c i j (2*i-k)

theorem block_at (hk : k ≤ 2*i) :
    (block Z z b c i j).coeff k = observed Z z b c i j (2*i-k) :=
  Diagonal.series_at _ (by omega)

theorem block_above (hk : 2*i < k) :
    (block Z z b c i j).coeff k = 0 := by
  unfold block Diagonal.series
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Finset.mem_range] at hv
  simp [show k ≠ v by omega]

theorem Chosen.rev (h : Chosen Z z b c i R) (k j : ℕ) :
    (reflect (2*i) (block Z z b c i j)).coeff k = observed Z z b c i j k := by
  rw [coeff_reflect]
  by_cases hk : k ≤ 2*i
  · rw [revAt_le hk,block_at (by omega),Nat.sub_sub_self hk]
  rw [revAt_eq_self_of_lt (by omega),block_above (by omega),h.late _ _ (by omega)]

theorem insert_const (P T : K[X]) : T ∣ P.comp T-C (P.coeff 0) := by
  obtain ⟨Q,hQ⟩ := Diagonal.split_one P
  refine ⟨Q.comp T,?_⟩
  rw [coeff_zero_eq_eval_zero]
  conv_lhs => lhs;rw [hQ,add_comp,C_comp,mul_comp,X_comp]
  ring

theorem insert_two (P T : K[X]) :
    T^2 ∣ P.comp T-(C (P.coeff 0)+T*C (P.coeff 1)) := by
  obtain ⟨Q,hQ⟩ := Diagonal.split_one P
  obtain ⟨R,hR⟩ := insert_const Q T
  have he := congrArg (fun S : K[X] => S.coeff 1) hQ
  simp only [coeff_add,coeff_C,one_ne_zero,ite_false,zero_add] at he
  change P.coeff 1 = (X*Q).coeff (0+1) at he
  rw [coeff_X_mul] at he
  refine ⟨R,?_⟩
  rw [coeff_zero_eq_eval_zero,he]
  conv_lhs => lhs;rw [hQ,add_comp,C_comp,mul_comp,X_comp]
  linear_combination T*hR

theorem Chosen.top_dvd (h : Chosen Z z b c i R) :
    pairBase z ∣ R-pairPoly (z^2) (block Z z b c i 0) (block Z z b c i 1) := by
  let O := block Z z b c i 0
  let E := block Z z b c i 1
  have ht : pairBase z ∣ R-(X*C (O.coeff 0)+C (E.coeff 0)) := by
    unfold O E
    rw [block_at (by omega),block_at (by omega),Nat.sub_zero,h.top,h.top,pow_zero,one_mul,pow_one]
    exact read_one R z
  change pairBase z ∣ R-(X*O.comp (pairBase z)+E.comp (pairBase z))
  convert dvd_sub ht (dvd_add (dvd_mul_of_dvd_right (insert_const O (pairBase z)) X)
    (insert_const E (pairBase z))) using 1
  ring

theorem Chosen.near_dvd (h : Chosen Z z b c i R) (hi : 1 ≤ i) (hb : b = 0) :
    pairBase z^2 ∣ R-pairPoly (z^2) (block Z z b c i 0) (block Z z b c i 1) := by
  let O := block Z z b c i 0
  let E := block Z z b c i 1
  have ht : pairBase z^2 ∣ R-((X*C (O.coeff 0)+C (E.coeff 0))+
      pairBase z*(X*C (O.coeff 1)+C (E.coeff 1))) := by
    unfold O E
    simp only [block_at (show 0 ≤ 2*i by omega),block_at (show 1 ≤ 2*i by omega),
      Nat.sub_zero,h.top,h.near hb,pow_zero,one_mul,pow_one]
    exact read_twice R z
  change pairBase z^2 ∣ R-(X*O.comp (pairBase z)+E.comp (pairBase z))
  convert dvd_sub ht (dvd_add (dvd_mul_of_dvd_right (insert_two O (pairBase z)) X)
    (insert_two E (pairBase z))) using 1
  ring

end Fourth

end J2.Seven360
