module

public import J2.ThreeEightyFour.TripleInfinity
public import J2.ThreeEightyFour.TripleDual
public import J2.ThreeEightyFour.TripleDirection

/-! # Two rational functions with fourteen coincident coefficients at infinity -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial

variable {K : Type*} [Field K]
    {A H L T R : K[X]} {c α : K}

local notation "ι" => algebraMap K[X] (RatFunc K)

def rate (A L : K[X]) := ι A/ι L

variable [CharZero K]

namespace System
variable (h : System 6 A H L T R c α)
include h

omit [CharZero K] in
theorem rate_ne : rate A L ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero h.ma.ne_zero) (RatFunc.algebraMap_ne_zero h.ml.ne_zero)

omit [CharZero K] in
theorem rate_degree : (rate A L).intDegree = -1 := by
  rw [rate,RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero h.ma.ne_zero) (RatFunc.algebraMap_ne_zero h.ml.ne_zero),
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,h.da,h.lengths.2.2]
  rfl

omit [CharZero K] in
theorem bound {U : K[X]} (hu : U.natDegree ≤ 1) : Upper (rate A L*ι U) 0 :=
  ((Upper.of_le h.rate_degree.le).mul (Upper.of_le
    (show (ι U).intDegree ≤ 1 by rw [RatFunc.intDegree_polynomial];exact_mod_cast hu))).mono
    (by decide)

/-- The error in the homogeneous equation for the pair of coordinates. -/
theorem first_gap :
    Upper ((rate A L*ι T)^5-RatFunc.C α-rate A L*ι R) (-14) := by
  have hl : ι L ≠ 0 := RatFunc.algebraMap_ne_zero h.ml.ne_zero
  have he := congrArg (ι) h.split
  simp only [map_mul,map_pow,map_add,RatFunc.algebraMap_C] at he
  have hd : (rate A L*ι T)^5-RatFunc.C α-rate A L*ι R =
      ι (T^5*(A^5-H*L^4))/ι (L^5) := by
    unfold rate
    rw [map_mul,map_sub,map_mul,map_pow,map_pow,map_pow,map_pow]
    field_simp
    linear_combination (ι L)^4*he
  rw [hd]
  apply Upper.of_le
  have hp := mul_ne_zero (pow_ne_zero 5 h.mt.ne_zero) h.gap.1
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero (pow_ne_zero _ h.ml.ne_zero)),
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
    natDegree_mul (pow_ne_zero _ h.mt.ne_zero) h.gap.1,natDegree_pow,natDegree_pow,h.lengths.2.2]
  have := h.gap.2
  have := h.td
  omega

/-- The same gap after replacing the sextic and quadratic by homogeneous forms. -/
theorem second_gap :
    Upper ((rate A L)^6*ι A-(rate A L)^2*ι H) (-14) := by
  have hl : ι L ≠ 0 := RatFunc.algebraMap_ne_zero h.ml.ne_zero
  have hd : (rate A L)^6*ι A-(rate A L)^2*ι H =
      ι (A^2*(A^5-H*L^4))/ι (L^6) := by
    unfold rate
    simp only [map_mul,map_sub,map_pow]
    field_simp
  rw [hd]
  apply Upper.of_le
  have hp := mul_ne_zero (pow_ne_zero 2 h.ma.ne_zero) h.gap.1
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero (pow_ne_zero _ h.ml.ne_zero)),
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
    natDegree_mul (pow_ne_zero _ h.ma.ne_zero) h.gap.1,natDegree_pow,natDegree_pow,
    h.da,h.lengths.2.2]
  have := h.gap.2
  omega

omit h [CharZero K] in
theorem transfer {U B : K[X]} {s : K} {p : ℕ → K} {n : ℕ}
    (hp : B = binary C n p U (C s)) (r : RatFunc K) :
    binary RatFunc.C n p (r*ι U) (r*ι (C s)) = r^n*ι B := by
  rw [hp,scale_binary,map_binary,RatFunc.algebraMap_comp_C]

theorem contact {U x y : K[X]} {s : K} {l : ℕ → K} {z : RatFunc K}
    (hu : U.natDegree = 1) (hs : s ≠ 0) (hz : z ≠ 0) (hd : z.intDegree = -1)
    (hx : Upper (eval₂RingHom RatFunc.C z x-rate A L*ι U) (-14))
    (hy : Upper (eval₂RingHom RatFunc.C z y-rate A L*ι (C s)) (-14))
    (hl : Separates x y l) : False := by
  obtain ⟨p,hp,ha⟩ := represent hu hs h.da h.ma.ne_zero
  obtain ⟨q,_,hb⟩ := represent hu hs h.lengths.2.1 h.mh.ne_zero
  have h₀ := (Upper.of_le hd.le).mono (by decide : (-1:ℤ) ≤ 0)
  have hc := close_binary (h₀.eval x) (h₀.eval y) (h.bound hu.le)
    (h.bound (by rw [natDegree_C];decide)) hx hy
  have hp' := hc 6 p
  have hq' := hc 2 q
  rw [transfer ha] at hp'
  rw [transfer hb] at hq'
  apply hl.refute (q := q) hp
  apply pull_coefficient hz hd
  rw [map_sub,map_binary,map_binary,eval₂RingHom_comp_C]
  have hv := (hp'.sub hq').add h.second_gap
  rw [show ∀ a b c d : RatFunc K, (a-b-(c-d))+(b-d) = a-c by intros; ring] at hv
  exact hv

end System

end J2.ThreeEightyFour.TripleColumn
