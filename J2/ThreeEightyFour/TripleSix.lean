module

public import J2.ThreeEightyFour.TripleContact
public import J2.ThreeEightyFour.TripleCertificate

/-! # Eliminating six triple points at the two possible limiting values of w -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A H L T R : K[X]} {c α : K}

local notation "ι" => algebraMap K[X] (RatFunc K)

namespace System
variable (h : System 6 A H L T R c α)
include h

theorem scalar (ht : T = 1) : False := by
  have he := h.first_gap
  rw [ht,map_one,mul_one] at he
  apply h.contact (z := rate A L) (s := 1) (h.constant_direction ht) one_ne_zero
    h.rate_ne h.rate_degree _ _ (separatesZero h.an)
  · simpa [nearZero] using he
  · simp only [coe_eval₂RingHom,eval₂_X,map_one,mul_one,sub_self]
    exact Upper.zero

theorem moving (ht : T.natDegree = 1) : False := by
  obtain ⟨s,hs,hr,hd⟩ := h.linear_direction ht
  let z := rate A L*ι T-1
  have hl : ι L ≠ 0 := RatFunc.algebraMap_ne_zero h.ml.ne_zero
  have hn : ι (A*T-L) ≠ 0 := by
    intro he
    have hv : A*T-L = 0 := RatFunc.algebraMap_injective K (he.trans (map_zero _).symm)
    rw [hv,natDegree_zero] at hd
    contradiction
  have he : z = ι (A*T-L)/ι L := by
    unfold z rate
    rw [map_sub,map_mul]
    field_simp
  have hz : z ≠ 0 := by rw [he];exact div_ne_zero hn hl
  have hv : z.intDegree = -1 := by
    rw [he,RatFunc.intDegree_div hn hl,RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial,hd,h.lengths.2.2]
    rfl
  have ha : α+4-4 ≠ 0 := by simpa using h.an
  apply h.contact ht hs hz hv _ _ (separatesOne ha)
  · rw [map_add,map_one,coe_eval₂RingHom,eval₂_X,show 1+z = rate A L*ι T by unfold z;ring,
      sub_self]
    exact Upper.zero
  · have he' : eval₂RingHom RatFunc.C z (nearOne (α+4))-rate A L*ι (C s) =
        (rate A L*ι T)^5-RatFunc.C α-rate A L*ι R := by
      rw [← hr,map_sub,map_mul,RatFunc.algebraMap_C,nearOne]
      simp only [map_sub,map_add,map_mul,map_pow,map_one,coe_eval₂RingHom,
        eval₂_X,eval₂_C,map_ofNat]
      have hz' : 1+z = rate A L*ι T := by unfold z;ring
      rw [hz']
      unfold z
      ring
    rw [he']
    exact h.first_gap

theorem six : False := by
  have := h.td
  rcases (show T.natDegree = 0 ∨ T.natDegree = 1 by omega) with ht|ht
  · exact h.scalar (monic_scalar h.mt ht)
  exact h.moving ht

end System

end J2.ThreeEightyFour.TripleColumn
