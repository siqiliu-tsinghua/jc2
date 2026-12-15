module

public import J2.TripleSpectrum.Width
public import J2.Exchange.Bracket

/-! # Scaling the local parameter by the common cubic -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

open Exchange

/-- Divide each row after the substitution x ↦ x F(Y). -/
structure Scaled (F : K[X]) (m : ℕ) (P U : Plane K) : Prop where
  ne : F ≠ 0
  base : border P = F^m
  eqn : scale 1 F P = vertical F^m*U

theorem scaled (hne : F ≠ 0) (hp : border P = F^m)
    (h : ∀ i, F^(m-i) ∣ coeffX P i) : ∃ U, Scaled F m P U := by
  have hv (i : ℕ) : F^m ∣ F^i*coeffX P i :=
    (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans (by
      rw [pow_add]; exact mul_dvd_mul_left _ (h i))
  choose q hq using hv
  obtain ⟨n,hn⟩ := bound_exists P (axis 0)
  refine ⟨∑ i ∈ Finset.range (n.toNat+1), x K^i*vertical (q i),hne,hp,?_⟩
  apply coeffX_ext
  intro t
  have ht := Exchange.row (by decide : 0 < 1) F P t
  rw [one_mul] at ht
  rw [ht,← map_pow,coeffX_vertical_mul,coeffX_sum,Finset.sum_eq_single t]
  · rw [coeffX_x_vertical,ite_eq_left rfl,hq]
  · intro j _ hj
    rw [coeffX_x_vertical,ite_eq_right (Ne.symm hj)]
  intro hi
  rw [Finset.mem_range] at hi
  rw [coeffX_x_vertical,ite_eq_left rfl]
  apply mul_left_cancel₀ (pow_ne_zero m hne)
  rw [← hq,hn.coeffX_zero (by omega),mul_zero,mul_zero]

namespace Scaled
variable (h : Scaled F m P U)
include h

theorem row (i : ℕ) : F^i*coeffX P i = F^m*coeffX U i := by
  have he := Exchange.row (by decide : 0 < 1) F P i
  rw [one_mul,h.eqn,← map_pow,coeffX_vertical_mul] at he
  exact he.symm

theorem unit : border U = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero m h.ne)
  simpa [h.base] using (h.row 0).symm

theorem read (hi : i ≤ m) : coeffX P i = F^(m-i)*coeffX U i := by
  apply mul_left_cancel₀ (pow_ne_zero i h.ne)
  rw [h.row,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem high (hi : m < i) : F ∣ coeffX U i := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  have he := h.row i
  rw [hj,pow_add,pow_succ,mul_assoc,mul_assoc] at he
  rw [hj]
  exact ⟨_,(mul_left_cancel₀ (pow_ne_zero _ h.ne) he).symm⟩

end Scaled

structure Regular (A B U V : Plane K) (z J : K) : Prop extends Frame A B z J where
  left : Scaled (cubic z) 3 A U
  right : Scaled (cubic z) 5 B V

theorem Frame.regular [CharZero K] [IsAlgClosed K] (h : Frame A B z J) :
    ∃ U V, Regular A B U V z J := by
  obtain ⟨U,hu⟩ := scaled (monic z).ne_zero h.first (fun i => (h.coefficients i).1)
  obtain ⟨V,hv⟩ := scaled (monic z).ne_zero h.second (fun i => (h.coefficients i).2)
  exact ⟨U,V,h,hu,hv⟩

theorem Regular.source_scaled (h : Regular A B U V z J) :
    localJac 3 5 U V = x K^9*vertical (C J*cubic z) := by
  have hn : vertical (cubic z) ≠ 0 := by
    intro he
    exact (monic z).ne_zero (by rw [← border_vertical (cubic z),he,map_zero])
  have ht := Exchange.bracket h.left.ne h.left.eqn h.right.eqn
  norm_num [h.source,Exchange.scale] at ht
  apply mul_left_cancel₀ (pow_ne_zero 8 hn)
  rw [map_mul,vertical_C]
  linear_combination -ht

end J2.TripleSpectrum
