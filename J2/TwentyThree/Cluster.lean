module

public import J2.Seventeen.Distinct

/-! # A single residue class for the remaining roots at the prime nineteen -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Good

variable {K : Type*} [Field K] {T G R : K[X]}

theorem clustered_linear [CharP K 19] [IsAlgClosed K] (ht : T.coeff 0 = 1)
    (hg : G.coeff 0 = 1) (hR : R.coeff 0 = 1) (dg : G.natDegree ≤ 7)
    (hn : ¬ (T = 1 ∧ G = 1 ∧ R = 1)) (hd : G^3 = T*R)
    (he : bracket 1 4 T G = 0) : ∃ (a : K) (m : ℕ), a ≠ 0 ∧
      5 ≤ m ∧ m ≤ G.natDegree ∧ 19 ≤ m + R.natDegree ∧ T = linear a^(4*m-19) := by
  have nt := Good.ne_zero ht
  have ng := Good.ne_zero hg
  have nr := Good.ne_zero hR
  have hh : (↑(1:ℕ):K[X])*derivative T*G = ↑(4:ℕ)*T*derivative G := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    unfold bracket at he
    linear_combination he
  have ho (a : K) : (G.rootMultiplicity a = 0 ∧ T.rootMultiplicity a = 0) ∨
      (5 ≤ G.rootMultiplicity a ∧ 0 < T.rootMultiplicity a ∧ T.rootMultiplicity a < 19) := by
    have hi := (order_le_degree G a).trans dg
    have hw := orders 19 1 4 nt ng hh a
    have hd' := congrArg (fun f : K[X] => f.rootMultiplicity a) hd
    rw [order_pow ng,rootMultiplicity_mul (mul_ne_zero nt nr)] at hd'
    rw [one_mul] at hw
    by_cases hb : 4*G.rootMultiplicity a < 19
    · rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (show T.rootMultiplicity a < 19 by omega)] at hw
      omega
    rw [Nat.mod_eq_sub_mod (by omega : 19 ≤ 4*G.rootMultiplicity a),
      Nat.mod_eq_of_lt (show 4*G.rootMultiplicity a-19 < 19 by omega)] at hw
    by_cases hl : T.rootMultiplicity a < 19
    · rw [Nat.mod_eq_of_lt hl] at hw
      omega
    rw [Nat.mod_eq_sub_mod (by omega : 19 ≤ T.rootMultiplicity a),
      Nat.mod_eq_of_lt (show T.rootMultiplicity a-19 < 19 by omega)] at hw
    omega
  have hne : G ≠ 1 := by
    intro h
    rw [h,one_pow] at hd
    have ha := congrArg natDegree hd
    rw [natDegree_mul nt nr,natDegree_one] at ha
    apply hn
    exact ⟨by rw [eq_C_of_natDegree_eq_zero (show T.natDegree = 0 by omega),ht,map_one],
      h,by rw [eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by omega),hR,map_one]⟩
  obtain ⟨a,ha,hg'⟩ := get_root hg hne
  obtain ⟨hi,hj,hk⟩ := (ho a).resolve_left (by omega)
  have hu := Good.single ht ha (fun y hy => by
    have := (Cover.two_orders ng hy).trans dg
    have := ho y
    omega)
  have hw := orders 19 1 4 nt ng hh a
  rw [one_mul,Nat.mod_eq_of_lt hk] at hw
  have hg₁ := order_le_degree G a
  rw [Nat.mod_eq_sub_mod (by omega : 19 ≤ 4*G.rootMultiplicity a),
    Nat.mod_eq_of_lt (show 4*G.rootMultiplicity a-19 < 19 by omega)] at hw
  have he₁ := congrArg (fun f : K[X] => f.rootMultiplicity a) hd
  rw [order_pow ng,rootMultiplicity_mul (mul_ne_zero nt nr)] at he₁
  exact ⟨-a⁻¹,G.rootMultiplicity a,neg_ne_zero.mpr (inv_ne_zero ha),hi,hg₁,
    by have := order_le_degree R a; omega,by rw [← hw,← hu]⟩

theorem clustered [CharP K 19] [IsAlgClosed K] (ht : T.coeff 0 = 1)
    (hg : G.coeff 0 = 1) (hR : R.coeff 0 = 1) (dg : G.natDegree ≤ 7)
    (hn : ¬ (T = 1 ∧ G = 1 ∧ R = 1)) (hd : G^3 = T*R)
    (he : bracket 1 4 T G = 0) : T.coeff 1 ≠ 0 := by
  obtain ⟨a,m,ha,hm,hm',_,hu⟩ := clustered_linear ht hg hR dg hn hd he
  rw [hu,Seventeen.linear_coeff,Nat.choose_one_right,pow_one]
  exact mul_ne_zero (natCast_nonzero (by omega) (by omega)) ha

theorem clock_scale [CharZero K] [IsAlgClosed K]
    (D : ValuationSubring K) {E : Type*} [Field E] [CharP E 19] [IsAlgClosed E]
    (φ : D →+* E) (ht : T.coeff 0 = 1)
    (hg : G.coeff 0 = 1) (dg : G.natDegree ≤ 7) (dn : T.natDegree ≠ 0)
    (hd : T ∣ G^3) (he : bracket 1 4 T G = 19*(T-T*G)) :
    ∃ (a : K) (W : Polynomial D), a ≠ 0 ∧ W.map D.subtype = Good.dilate a T ∧
      ∃ (y : E) (m : ℕ), y ≠ 0 ∧ 5 ≤ m ∧ m ≤ G.natDegree ∧
        19 + T.natDegree ≤ m + 3*G.natDegree ∧ W.map φ = linear y^(4*m-19) := by
  obtain ⟨R,hr⟩ := hd
  have hR := unit_origin_pow hg 3
  rw [hr,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,ht,
    one_mul,← coeff_zero_eq_eval_zero] at hR
  let v : Fin 3 → K[X] := ![T,G,R]
  have hv (i : Fin 3) : (v i).natDegree ≤ max T.natDegree (max G.natDegree R.natDegree) := by
    fin_cases i
    · exact le_max_left ..
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have h0 (i : Fin 3) : (v i).coeff 0 = 1 := by
    fin_cases i
    · exact ht
    · exact hg
    · exact hR
  obtain ⟨a,w,ha,hw,i,k,hk,hx⟩ := integral_family D v hv h0 ⟨0,dn⟩
  have h₀ (i : Fin 3) : ((w i).map φ).coeff 0 = 1 := by
    have hz : (w i).coeff 0 = 1 := D.subtype_injective (by
      rw [← coeff_map,hw,coeff_dilate,h0,pow_zero,one_mul,map_one])
    rw [coeff_map,hz,map_one]
  have hd' : w 1^3 = w 0*w 2 := by
    apply Polynomial.map_injective D.subtype D.subtype_injective
    rw [Polynomial.map_pow,Polynomial.map_mul,hw,hw,hw,← map_pow,← map_mul]
    exact congrArg (fun y : K[X] => Good.dilate a y) hr
  have he' : bracket 1 4 (w 0) (w 1) = 19*(w 0-w 0*w 1) := by
    apply Polynomial.map_injective D.subtype D.subtype_injective
    rw [← bracket_map,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,
      hw,hw,bracket_dilate,show v 0 = T by rfl,show v 1 = G by rfl]
    simpa only [map_mul,map_sub,map_ofNat,Polynomial.map_ofNat] using congrArg (fun y : K[X] => Good.dilate a y) he
  refine ⟨a,w 0,ha,hw 0,?_⟩
  obtain ⟨y,m,hy,h₁,h₂,h₃,hy'⟩ := clustered_linear (h₀ 0) (h₀ 1) (h₀ 2) ((degree_reduce φ (hw 1)).trans dg)
    (by
      rintro ⟨h₁,h₂,h₃⟩
      have hh : (w i).map φ = 1 := by fin_cases i <;> assumption
      have hh' := congrArg (fun f : E[X] => f.coeff k) hh
      simp [hx,coeff_one,hk] at hh')
    (by rw [← Polynomial.map_pow,← Polynomial.map_mul,hd'])
    (by
      have hp : (19:E[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (E[X]) 19
      rw [bracket_map,he',Polynomial.map_mul,Polynomial.map_ofNat,hp,zero_mul])
  have hv₁ : ((w 1).map φ).natDegree ≤ G.natDegree := degree_reduce φ (hw 1)
  have hv₂ : ((w 2).map φ).natDegree ≤ R.natDegree := degree_reduce φ (hw 2)
  have hdeg := congrArg natDegree hr
  rw [natDegree_pow,natDegree_mul (Good.ne_zero ht) (Good.ne_zero hR)] at hdeg
  exact ⟨y,m,hy,h₁,h₂.trans hv₁,by omega,hy'⟩

theorem clock_first [CharZero K] [IsAlgClosed K] (ht : T.coeff 0 = 1)
    (hg : G.coeff 0 = 1) (dg : G.natDegree ≤ 7) (dn : T.natDegree ≠ 0)
    (hd : T ∣ G^3) (he : bracket 1 4 T G = 19*(T-T*G)) : T.coeff 1 ≠ 0 := by
  obtain ⟨D,hD⟩ := over_prime K (by decide : Nat.Prime 19)
  let E := AlgebraicClosure (IsLocalRing.ResidueField D)
  let φ := (algebraMap (IsLocalRing.ResidueField D) E).comp (IsLocalRing.residue D)
  obtain ⟨a,W,_,hw,y,m,hy,hm,hm',_,he'⟩ := clock_scale D φ ht hg dg dn hd he
  have hl : (W.map φ).coeff 1 ≠ 0 := by
    rw [he',Seventeen.linear_coeff,Nat.choose_one_right,pow_one]
    exact mul_ne_zero (natCast_nonzero (by omega) (by omega)) hy
  intro hz
  apply hl
  have hc : W.coeff 1 = 0 := D.subtype_injective (by
    rw [← coeff_map,hw,coeff_dilate,hz,zero_mul,map_zero])
  rw [coeff_map,hc,map_zero]

end J2.TwentyThree
