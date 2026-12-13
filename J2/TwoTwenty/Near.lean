module

public import J2.TwoTwenty.Frobenius

/-! # Normalizing the linear coefficient in the exceptional thirteenth power -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {F G U : Polynomial A} {φ : A →+* E}
local notation "D" => (1+X : Polynomial E)

theorem short_equal {m : ℕ} {f g : Polynomial E} (h : GD.Agree m f g)
    (hf : f.natDegree < m) (hg : g.natDegree < m) : f = g := by
  ext i
  by_cases hi : i < m
  · exact h.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)]

theorem one_add_degree {R : Type*} [CommRing R] [IsDomain R] (j : ℕ) :
    ((1+X:Polynomial R)^j).natDegree = j := by
  rw [natDegree_pow,add_comm,← C_1,natDegree_X_add_C,mul_one]

structure Near (φ : A →+* E) (F G U : Polynomial A) : Prop extends Model A F G U where
  first : F.coeff 1 = 13
  small : F.map φ = D^13
  large : G.map φ = D^7
  root : GD.Agree 31 (U.map φ) (D^25)

variable [CharP E 31]

theorem Model.near (h : Model A F G U) (h₁ : F.coeff 1 = 13)
    (hf : F.map φ = D^13) : Near φ F G U := by
  have hz : (U.map φ).coeff 0 = 1 := by rw [coeff_map,h.unit,map_one]
  have he := h.three.map φ
  rw [Polynomial.map_pow,hf] at he
  have hr := power31 hz he 21
  rw [show 3*21%31 = 1 by rfl,pow_one,← pow_mul] at hr
  have hs : (D).coeff 0 = 1 := by simp
  have hu : GD.Agree 31 (U.map φ) (D^25) := hr.trans (mod31 hs _)
  refine ⟨h,h₁,hf,?_,hu⟩
  have hg := h.four.map φ
  rw [Polynomial.map_pow] at hg
  have hh := hg.symm.trans (hu.pow 4)
  rw [← pow_mul] at hh
  exact short_equal (hh.trans (mod31 hs _)) (natDegree_map_le.trans_lt
    (h.dg.trans_lt (by decide))) (by rw [one_add_degree]; decide)

theorem Model.normalize_first (h : Model A F G U) [IsLocalHom φ] {a : E}
    (ha : a ≠ 0) (hf : F.map φ = Good.linear a^13) :
    ∃ F G U, Near φ F G U := by
  have hn : (13:E) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact Good.natCast_nonzero (by decide) (by decide)
  have hh : φ (F.coeff 1) = 13*a := by
    rw [← coeff_map,hf,coeff_linear]
    simp
  have hu : IsUnit (F.coeff 1) := isUnit_of_map_unit φ _ (isUnit_iff_ne_zero.mpr
    (hh.trans_ne (mul_ne_zero hn ha)))
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  let z := 13*v
  have he : F.coeff 1*z = 13 := by rw [show z = 13*v from rfl,mul_left_comm,hv,mul_one]
  have hw := congrArg φ he
  rw [map_mul,hh,map_ofNat,mul_assoc] at hw
  have hz : a*φ z = 1 := mul_left_cancel₀ hn (by rw [hw,mul_one])
  have hz' : z ≠ 0 := fun he => by simp [he] at hz
  refine ⟨_,_,_,(h.stretch hz').near (by rw [Good.stretch_coeff,pow_one,he]) ?_⟩
  rw [Good.stretch_map,hf,map_pow,dilate_linear,hz]
  simp [Good.linear]

theorem Model.exception [IsAlgClosed K] [CharZero K] (h : Model A F G U)
    (ho : Ordinary E) [IsLocalHom φ] (hc : Candidate (F.map φ)) :
    ∃ F G U, Near φ F G U := by
  have he := h.three.map φ
  rw [Polynomial.map_pow] at he
  obtain ⟨_,ha,hf⟩ := ho.exception (h.reduce φ) (by rw [coeff_map,h.unit,map_one]) he hc
  exact h.normalize_first ha hf

end J2.TwoTwenty
