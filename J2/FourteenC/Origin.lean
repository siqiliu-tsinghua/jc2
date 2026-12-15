module

public import J2.FourteenC.Moving
public import J2.LogBlock.AtZero

/-! # The cubic factor at the origin for the separated third family -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

theorem remainder {L : Type*} [Field L] [CharP L 5] {d k : L} (hd : d ≠ 0)
    (he : X^3+C d ∣ X*derivative (X^3+C d)*X^4-C k) : False := by
  obtain ⟨p,hp⟩ := he
  simp only [map_add,derivative_C,add_zero,derivative_X_pow,Nat.cast_ofNat,map_ofNat] at hp
  have hh : X^3+C d ∣ C (3*d^2)*X-C k := by
    refine ⟨p-3*X*(X^3-C d),?_⟩
    rw [map_mul,map_ofNat,map_pow]
    linear_combination hp
  have hz := eq_zero_of_dvd_of_natDegree_lt hh (by
    rw [natDegree_X_pow_add_C]
    exact lt_of_le_of_lt (by compute_degree!) (by decide : 1 < 3))
  have ht := congrArg (fun f => Polynomial.coeff f 1) hz
  simp only [coeff_sub,coeff_C_mul,coeff_X_one,coeff_C,ite_eq_right (by decide : (1:ℕ) ≠ 0),
    mul_one,sub_zero,coeff_zero] at ht
  have hn : (3:L) ≠ 0 := by
    simpa using (show ((3:ℕ):L) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff L 5];decide)
  exact mul_ne_zero hn (pow_ne_zero _ hd) ht

variable [CharZero K] [CharP (ResidueField O) 5]

theorem coefficient (z : Zoom 1 P Q (5*s.u) U) (hp : P.natDegree = 3)
    (hq : Q.natDegree = 4) (hd : red z.d ≠ 0)
    (hb : red (z.F.coeff 2) = 0) : red (z.F.coeff 1) ≠ 0 := by
  intro hh
  obtain ⟨k,hk⟩ := z.remainder
  have he : z.F.map red = X^3+C (red (z.F.coeff 0)) := by
    conv_lhs => rw [cubic z.first.monic (z.first.size.trans hp)]
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,map_C,map_X,hb,hh,
      map_zero,zero_mul,add_zero]
  rw [he,z.four hq,pow_one] at hk
  exact remainder (z.block.off_zero hd) hk

/-- The fixed triple has a nonzero linear coefficient at weight 120 once the
quadratic coefficient is known to be strictly deeper than weight 60. -/
theorem origin [IsAlgClosed K] (r : Gauge O 420) (s : Setup O) (h : Fixed 3 4 (5*s.u) P) :
    r.π^60 ∣ P.coeff 2 ∧ r.π^120 ∣ P.coeff 1 ∧ r.π^180 ∣ P.coeff 0 ∧
      (r.π^84 ∣ P.coeff 2 → LogBlock.Level (r.π^120) (P.coeff 1)) := by
  obtain ⟨hp,Q,U,hq,⟨z⟩⟩ := h.zoom s.low s.ne (by decide)
  have hd := z.rigid (by intro h₀;contradiction) (fixed_rigid (.inr (.inr ⟨hp,hq⟩)))
  have hl := z.level s.unit hd
  rw [hp,hq] at hl
  have hw := r.order hl (by decide) (by decide : 60*height 1 3 4 = 420)
  refine ⟨z.first.divides z.nz hw.dvd (by rw [hp]),
    z.first.divides z.nz hw.dvd (by rw [hp]),
    z.first.divides z.nz hw.dvd (by rw [hp]),fun hx => ?_⟩
  apply z.first.lead z.nz hw (by rw [hp])
  exact coefficient z hp hq hd (z.first.silent z.nz hw r.low (by rw [hp];decide) hx)

end J2.FourteenC
