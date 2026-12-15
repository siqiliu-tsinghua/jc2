module

public import J2.Fourteen.Column
public import J2.Good.Specialize
public import J2.Good.Contract

/-! # Integral dilation with the primitive at order twenty-five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

theorem Angle.change (h : Angle f g J) (ha : a ≠ 0) :
    Angle (dilate a f) (dilate a g) (J*a^25) := by
  refine ⟨by simp [coeff_dilate,h.first],by simp [coeff_dilate,h.second],
    (dilate_degree ..).trans h.fd,(dilate_degree ..).trans h.gd,
    mul_ne_zero h.nz (pow_ne_zero _ ha),?_⟩
  rw [← bracket_eq,bracket_dilate,bracket_eq,h.law,map_mul,map_pow,dilate_X,dilate_C,
    mul_pow,map_mul,map_pow,mul_assoc]

/-- The normalized polynomial remainder keeps the equation at the prime
dividing the order of contact. Its leading constant may reduce to zero. -/
structure Model (f g l : R[X]) (c : R) : Prop extends Balance 5 4 25 f g l where
  powers : f^5-g^4 = C c*(X^25*l)
  source : bracket 5 4 f g = 25*(C c*X^25)

theorem Model.map {S : Type*} [CommRing S] {F G L : R[X]} {t : R}
    (h : Model F G L t) (φ : R →+* S) :
    Model (F.map φ) (G.map φ) (L.map φ) (φ t) := by
  refine ⟨h.toBalance.map φ,?_,?_⟩
  · simpa only [Polynomial.map_pow,Polynomial.map_sub,map_C,Polynomial.map_mul,map_X] using
      congrArg (Polynomial.map φ) h.powers
  rw [bracket_map,h.source]
  simp

theorem Angle.auxiliary [CharZero K] (h : Angle f g J) (hl : Balance 5 4 25 f g l) :
    Model f g l ((f^5-g^4).coeff 25) := by
  have hh := hl.first
  rw [bracket_eq,h.law] at hh
  push_cast at hh
  let c := (f^5-g^4).coeff 25
  have he : 25*c = J := by
    have ht := congrArg (fun p => coeff p 25) hh
    rw [← map_ofNat C (n := 25),coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
      ite_eq_left le_rfl,Nat.sub_self,hl.l0,mul_one] at ht
    exact ht
  refine ⟨hl,?_,?_⟩
  · rw [← he,map_mul,map_ofNat] at hh
    apply mul_left_cancel₀ (by norm_num : (25:K[X]) ≠ 0)
    change 25*(f^5-g^4) = 25*(C c*(X^25*l))
    linear_combination hh
  rw [bracket_eq,h.law,← he,map_mul,map_ofNat,mul_assoc]

theorem Angle.model [CharZero K] {O : ValuationSubring K}
    {F G L : O[X]} (h : Angle (F.map O.subtype) (G.map O.subtype) J)
    (hl : Balance 5 4 25 (F.map O.subtype) (G.map O.subtype) (L.map O.subtype)) :
    Model F G L ((F^5-G^4).coeff 25) := by
  have hu := h.auxiliary hl
  rw [← Polynomial.map_pow,← Polynomial.map_pow,← Polynomial.map_sub,coeff_map] at hu
  refine ⟨Balance.of_map O.subtype O.subtype_injective hl,
    Polynomial.map_injective O.subtype O.subtype_injective ?_,
    Polynomial.map_injective O.subtype O.subtype_injective ?_⟩
  · simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]
      using hu.powers
  rw [← bracket_map,hu.source]
  simp

structure Visible (f g l : K[X]) (c : K) : Prop extends Model f g l c where
  fd : f.natDegree ≤ 11
  gd : g.natDegree ≤ 14
  ld : l.natDegree ≤ 31
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1

theorem Angle.normalize [CharZero K] [IsAlgClosed K] (h : Angle f g J)
    {O : ValuationSubring K} (φ : O →+* E) :
    ∃ (a : K) (F G L : O[X]) (t : O), a ≠ 0 ∧ F.map O.subtype = dilate a f ∧
      G.map O.subtype = dilate a g ∧ Model F G L t ∧
      Visible (F.map φ) (G.map φ) (L.map φ) (φ t) := by
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide : 0 < 5) (by decide : 0 < 4)
    (by decide : 0 < 25) h.first h.second h.nz h.law
  have df := h.fd
  have dg := h.gd
  have dl : l.natDegree ≤ 31 := by omega
  have hf := GD.theta_le 5 4 f g
  rw [h.law,natDegree_C_mul h.nz,natDegree_X_pow] at hf
  let b : Fin 3 → Polynomial K := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 31 := by
    fin_cases i
    · exact df.trans (by decide)
    · exact dg.trans (by decide)
    · exact dl
  have hb₀ (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact h.first
    · exact h.second
    · exact hl.l0
  obtain ⟨a,w,ha,hw,i,j,hj,hx⟩ := integral_family O b hb hb₀
    ⟨0,show f.natDegree ≠ 0 by omega⟩
  have hs : Model (w 0) (w 1) (w 2) (((w 0)^5-(w 1)^4).coeff 25) := by
    apply Angle.model (J := J*a^25)
    · rw [hw,hw]; exact h.change ha
    rw [hw,hw,hw]
    exact hl.dilation a
  refine ⟨a,w 0,w 1,w 2,_,ha,hw 0,hw 1,hs,hs.map φ,
    (degree_reduce φ (hw 0)).trans df,(degree_reduce φ (hw 1)).trans dg,
    (degree_reduce φ (hw 2)).trans dl,?_⟩
  by_contra! he
  have hh : (w i).map φ = 1 := by
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  have ht := congrArg (fun u => coeff u j) hh
  simp [hx,coeff_one,hj] at ht

end J2.Fourteen
