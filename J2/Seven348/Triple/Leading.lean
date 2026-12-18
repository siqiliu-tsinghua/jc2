module

public import J2.Seven348.Triple.Cartier

/-! # The first Cartier coefficient controls the difference of the two cubics -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

variable {K O : Type*} [Field K] [CharP K 17] [CommRing O] [IsDomain O] [CharZero O]
    {T M G W F : K[X]} {A B D : Polynomial O} {a : O} {c : K}

omit [CharP K 17] in
theorem ClockData.lower (d : ClockData T M G 0) : (M-T).natDegree ≤ 2 := by
  apply Nat.le_of_lt_succ
  apply GD.degree_drop _ _ (by decide : 0 < 3)
  · exact (natDegree_sub_le ..).trans (by rw [d.size,d.degree]; exact le_rfl)
  rw [coeff_sub,← d.size,coeff_natDegree,d.mother.leadingCoeff,d.size,← d.degree,
    coeff_natDegree,d.monic.leadingCoeff,sub_self]

omit [CharP K 17] in
theorem ClockData.top (d : ClockData T M G 0)
    (he : T*W = derivative T*(M-T)^17-C c*G^3) (hr : 2*((M-T)^17).coeff 34 = W.coeff 33) :
    c = (M.coeff 2-T.coeff 2)^17 := by
  have hf : ((M-T)^17).natDegree ≤ 34 := by rw [natDegree_pow]; have := d.lower; omega
  have hh : (derivative T).natDegree ≤ 2 := (natDegree_derivative_le _).trans (by rw [d.degree])
  have hg : (G^3).natDegree = 36 := by rw [natDegree_pow,d.width]
  have hw : W.natDegree ≤ 33 := by
    by_cases hn : W = 0
    · simp [hn]
    have ht : (T*W).natDegree ≤ 36 := by
      rw [he]
      exact (natDegree_sub_le ..).trans (max_le
        (natDegree_mul_le.trans (by omega)) ((natDegree_C_mul_le ..).trans hg.le))
    rw [natDegree_mul d.monic.ne_zero hn,d.degree] at ht
    omega
  have hc := congrArg (fun p : K[X] => p.coeff 36) he
  have ht : T.coeff 3 = 1 := by rw [← d.degree,coeff_natDegree,d.monic.leadingCoeff]
  have ha : ((M-T)^17).coeff 34 = (M.coeff 2-T.coeff 2)^17 := by
    rw [show 34 = 17*2 from rfl,coeff_pow_of_natDegree_le d.lower,coeff_sub]
  rw [coeff_mul_add_eq_of_natDegree_le d.degree.le hw,coeff_sub,
    coeff_mul_add_eq_of_natDegree_le hh hf,coeff_C_mul,← hg,coeff_natDegree,
    (d.aux.pow 3).leadingCoeff,coeff_derivative] at hc
  norm_num [ht,← hr,ha] at hc
  linear_combination hc

theorem ClockData.cartier (d : ClockData A B D (17*a)) (φ : O →+* K) :
    let T := A.map φ
    let M := B.map φ
    let G := D.map φ
    G = M^4 ∧ φ a = (M.coeff 2-T.coeff 2)^17 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hr := d.map φ
  rw [map_mul,map_ofNat,show (17:K) = 0 from CharP.cast_eq_zero _ 17,zero_mul] at hr
  obtain ⟨W,hw,hd⟩ := d.integrate
  have he : (B*D^4-A^17).map φ = (B.map φ-A.map φ)^17 := by
    rw [sub_pow_char,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_pow,hr.fourth]
    ring
  refine ⟨hr.fourth,hr.top (W := W.map φ) ?_ ?_⟩
  · have hm := congrArg (Polynomial.map φ) hw
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,← derivative_map,he,
      Polynomial.map_mul,map_C,Polynomial.map_pow] at hm
    exact hm
  rw [← he,coeff_map,coeff_map,← hd,map_mul φ,map_ofNat φ 2]

structure Projection {L : Type*} [Field L] (R : ValuationSubring L)
    (T M : L[X]) (t m : Polynomial (ResidueField R)) : Prop where
  first : RedPoly R T t
  second : RedPoly R M m
  monic : t.Monic
  mother : m.Monic
  degree : t.natDegree = 3
  size : m.natDegree = 3
  distinct : m.coeff 2-t.coeff 2 ≠ 0
  sites : ∀ z, T.eval z = 0 → ∃ y, Red R z y ∧
    (derivative t).eval y*(m.eval y)^5 = (m.coeff 2-t.coeff 2)^17

end J2.Seven348.Triple
