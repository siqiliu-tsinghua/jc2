module

public import J2.FourteenB.Early

/-! # Comparing the mean of four roots with the mean of all nine -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


section
variable {R : Type*} [CommRing R] {f g : R[X]} {k : R}

theorem upper (hg : g.natDegree ≤ 4) (hf : f = g*(X^5+C k)) (i : ℕ) :
    f.coeff (5+i) = g.coeff i := by
  rw [hf,mul_add,coeff_add,coeff_mul_X_pow',ite_eq_left (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,coeff_mul_C,coeff_eq_zero_of_natDegree_lt (show g.natDegree < 5+i by omega),zero_mul,add_zero]

theorem lower (hf : f = g*(X^5+C k)) (hi : i ≤ 4) :
    f.coeff i = g.coeff i*k := by
  rw [hf,mul_add,coeff_add,coeff_mul_X_pow',ite_eq_right (by omega),coeff_mul_C,zero_add]

end

def Inside (d : O) (P A : O[X]) : Prop :=
  ∀ i : ℕ, i ≤ 4 → d ∣ P.coeff (5+i)-A.coeff i

local notation "φ" => proj d 1

theorem read_pair (hm : A.Monic) (ha : A.natDegree = 4)
    (he : P.map φ = A.map φ*(X^5+C (φ c))) : Tail d P ∧ Inside d P A := by
  have hh := upper (natDegree_map_le.trans ha.le) he
  have h₄ : (P.map φ).coeff 4 = φ c := by
    rw [lower he le_rfl,coeff_map,← ha,hm.coeff_natDegree,map_one,one_mul]
  constructor
  · intro i hi
    rw [← pow_one d,← same_cut,← coeff_map,map_mul,← coeff_map,← coeff_map,
      hh,h₄,lower he (by omega),mul_comm]
  intro i _
  rw [← pow_one d,← same_cut,← coeff_map,← coeff_map,hh]

variable [CharP (ResidueField O) 5]

theorem remove_five (hm : V.Monic) (hv : V.natDegree = 5)
    (he : derivative V = C d*U) : V.map φ = X^5+C (φ (V.coeff 0)) := by
  have h₅ := hm.coeff_natDegree
  rw [hv] at h₅
  have hz (i : ℕ) (hi : ¬5 ∣ i) : φ (V.coeff i) = 0 := by
    rw [vanish,pow_one];exact derivative_bound he hi
  conv_lhs => rw [V.as_sum_range_C_mul_X_pow,hv]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_zero,Polynomial.map_one,Polynomial.map_pow,map_X,map_C,h₅,map_one,
    hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),hz 4 (by decide),map_zero]
  ring

theorem centers (he : P = taylor a A*V) (hc : P.coeff 8 = 0)
    (hm : A.Monic) (ha : A.natDegree = 4) (h₃ : A.coeff 3 = 0)
    (hv : V.Monic) (hv' : V.natDegree = 5) (hl : derivative V = C d*U) :
    Tail d P ∧ Inside d P A := by
  have hh : P.map φ = (taylor a A).map φ*(X^5+C (φ (V.coeff 0))) := by
    rw [he,Polynomial.map_mul,remove_five hv hv' hl]
  have h₈ := upper (natDegree_map_le.trans (by rw [natDegree_taylor,ha])) hh 3
  rw [coeff_map,show 5+3=8 by decide,hc,map_zero,coeff_map,taylor_next hm ha,h₃,add_zero,
    map_mul] at h₈
  have hu := (number_unit O (n:=3+1) (by decide)).map φ
  have hz := hu.mul_right_eq_zero.mp h₈.symm
  rw [map_taylor,hz,taylor_zero] at hh
  exact read_pair hm ha hh

end J2.FourteenB
