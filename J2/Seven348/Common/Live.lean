module

public import Mathlib.LinearAlgebra.Vandermonde
public import J2.Seven348.Common.Base
public import J2.Minors.Leading
public import J2.Minors.RankOne

/-! # A nonzero principal determinant from the sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}
variable {T : ℕ → Plane K}
open Matrix Minors

omit [CharZero K] [IsAlgClosed K] in
theorem vandermonde_row {s : Finset K} {v : K → K} (hs : s.card = n)
    (hu : ∀ z ∈ s, v z ≠ 0) (hd : ∀ j, X^4 ∣ M j)
    (he : ∀ j, (M j).coeff 4 = ∑ z ∈ s, z^j*v z) :
    (principalDet M n).coeff (4*n) ≠ 0 := by
  let e := (Fintype.equivFinOfCardEq (α := ↥s) (show Fintype.card ↥s = n by simpa using hs)).symm
  let x : Fin n → K := fun i => (e i).val
  have hx : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  let A := Matrix.vandermonde x
  let D := Matrix.diagonal (fun i => v (x i))
  have ha : A.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hx
  have hne : (Aᵀ*D*A).det ≠ 0 := by
    rw [det_mul,det_mul,det_transpose,det_diagonal]
    exact mul_ne_zero (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => hu _ (e i).property)) ha
  have h (i j : Fin n) :
      At (4+0) (block M Fin.val Fin.val i j) ((Aᵀ*D*A) i j) := by
    obtain ⟨g,hg⟩ := hd (i.val+j.val)
    refine ⟨g,hg,?_⟩
    have he' := he (i.val+j.val)
    have ht : At 4 (M (i.val+j.val)) (g.eval 0) := ⟨g,hg,rfl⟩
    rw [ht.coeff] at he'
    rw [he',← Finset.sum_attach]
    change (∑ x : ↥s, x.val^(i.val+j.val)*v x.val) = _
    rw [← Equiv.sum_comp e,mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [D,A,mul_diagonal,transpose_apply,vandermonde_apply,pow_add,x]
    ring
  have hh := At.det (r := fun _ => 4) (s := fun _ => 0) h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero,
    mul_comm n 4] at hh
  exact hh.coeff.trans_ne hne

structure Mass (f : K[X]) (n : ℕ) : Prop where
  upper : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 7
  count : (group f 7).card = n
  size : n = 2 ∨ n = 3

theorem Mass.live (h : Mass f n) (g : Pair P Q R f J) (ht : Moments P Q T) :
    (principalDet (forward T 48) n).coeff (4*n) ≠ 0 := by
  obtain ⟨hd,v,hv,he⟩ := moments g ht h.upper
  exact vandermonde_row h.count hv hd he

end J2.Seven348.Common
