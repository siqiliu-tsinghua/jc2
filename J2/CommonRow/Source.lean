module

public import J2.CommonRow.Expansion

/-! # Preservation of the source and the index law under all polynomial corrections -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ}

/-- A nonconstant border with at least two roots and a nonzero monomial
Jacobian. Scaling the two components need not preserve the border units. -/
structure Column (r s D n : ℕ) (P Q : Plane K) (f : K[X]) : Prop where
  rp : 0 < r
  dp : 0 < D
  lt : n < (r+s)*D
  ne : f ≠ 0
  proper : ∃ z : K, 0 < f.rootMultiplicity z ∧ f.rootMultiplicity z < f.natDegree
  first : ∃ p : K, p ≠ 0 ∧ border P = C p*f^r
  second : ∃ q : K, q ≠ 0 ∧ border Q = C q*f^s
  source : ∃ J : K, J ≠ 0 ∧ localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q =
    MvPolynomial.C J*x K^n

variable [CharZero K]

/-- Only the first nonzero column of the source enters the bracket.
In particular the source can also vanish at some of the centres. -/
theorem Expansion.leadingJac (h : Expansion r s F) (hr : 0 < r) (hd : 0 < D)
    (hq : border Q ≠ 0) (hs : First (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) n g) :
    First (localJac (↑r*↑D) (↑(r*s*D:ℕ)) P (F D P Q)) n
      (r*border Q^(r-1)*g) := by
  obtain ⟨hg,W,hj,hw⟩ := hs
  rw [← Nat.cast_mul r D]
  induction h with
  | base =>
    have ht := localJac_pow (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q r
    have ht' := localJac_pow (↑(r*D:ℕ)) (↑(r*D:ℕ)) P P s
    rw [← Nat.cast_mul,← mul_assoc,hj] at ht
    rw [← Nat.cast_mul,← mul_assoc,mul_comm s r,
      show localJac (↑(r*D:ℕ)) (↑(r*D:ℕ)) P P = 0 by unfold localJac; ring,mul_zero] at ht'
    rw [localJac_sub,ht,ht',sub_zero]
    refine ⟨mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ hq)) hg,
      (r:Plane K)*Q^(r-1)*W,by ring,?_⟩
    rw [map_mul,map_mul,map_natCast,map_pow,hw]
  | @sub F u v k _ hk he α ih =>
    have ha := localJac_correction (i := u) (j := v) (E := ↑(r*D:ℕ)) (F := ↑(s*D:ℕ))
      (B := ↑(u*(r*D)+v*(s*D):ℕ)) (by push_cast; rfl)
      (T := ↑(r*s*D:ℕ)) (by
        rw [← he,add_mul,add_mul,add_assoc, mul_assoc u,mul_assoc v]
        exact_mod_cast Nat.le_add_left _ _) P Q α
    rw [show (↑(r*s*D:ℕ):ℤ) - ↑(u*(r*D)+v*(s*D):ℕ) = ↑(k*D:ℕ) by
      rw [← he]; push_cast; ring,Int.toNat_natCast,hj] at ha
    rw [localJac_sub,ha]
    have hlt : n < n+k*D := Nat.lt_add_of_pos_right (Nat.mul_pos hk hd)
    convert ih.subtract hlt
      (P^u*(MvPolynomial.C (v:K)*(Q^(v-1)*W))) α using 1
    rw [pow_add]
    ring

theorem Expansion.jac (h : Expansion r s F) (hr : 0 < r) (hd : 0 < D)
    (hf : f ≠ 0) (hq : q ≠ 0) (hQ : border Q = C q*f^s)
    (hJ : J ≠ 0) (hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^n) :
    First (localJac (↑r*↑D) (↑(r*s*D:ℕ)) P (F D P Q)) n
      (C ((r:K)*q^(r-1)*J)*f^((r-1)*s)) := by
  have hs : First (localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q) n (C J) :=
    ⟨C_ne_zero.mpr hJ,MvPolynomial.C J,hj.trans (mul_comm _ _),border_C _⟩
  have ht := h.leadingJac hr hd (by rw [hQ]; exact mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ hf)) hs
  rw [hQ,mul_pow,← pow_mul,mul_comm s (r-1)] at ht
  convert ht using 1
  rw [map_mul,map_mul,map_natCast,map_pow]
  ring

theorem Column.jac (h : Column r s D n P Q f) (e : Expansion r s F) :
    ∃ q, First (localJac (↑r*↑D) (↑(r*s*D:ℕ)) P (F D P Q)) n (C q*f^((r-1)*s)) := by
  obtain ⟨q,hq,hQ⟩ := h.second
  obtain ⟨J,hJ,hj⟩ := h.source
  exact ⟨_,e.jac h.rp h.dp h.ne hq hQ hJ hj⟩

theorem Column.exists_first (h : Column r s D n P Q f) (e : Expansion r s F) :
    ∃ i g, First (F D P Q) i g := by
  apply First.exists_of_ne
  intro hz
  obtain ⟨q,hq⟩ := h.jac e
  exact hq.nonzero (by simp [hz,localJac,radial])

theorem Column.law [IsAlgClosed K] (h : Column r s D n P Q f) (e : Expansion r s F)
    (ht : First (F D P Q) i g) : Law D (r*s*D) n f i g := by
  obtain ⟨q,hq⟩ := h.jac e
  obtain ⟨p,hp,he⟩ := h.first
  obtain ⟨z,hz,hz'⟩ := h.proper
  refine CommonRow.law h.rp h.dp hp h.ne hz hz' he hq ?_ ht
  have hf := Nat.sub_add_cancel h.rp
  linear_combination h.lt + s*D*hf

end J2.CommonRow
