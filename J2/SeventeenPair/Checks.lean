module

public import J2.Seventeen.Lift

/-! # The degree-five interpolation obstruction at the reduced angles -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial

open Seventeen GD Good
variable {K E : Type*} [Field K] [Field E] {f g S P Q A B L : K[X]} {a b x y z u v : K}

/-- The cleared numerator after substituting the three measured coefficients.
Each term has weight 42 for weights 1, 2, 6, 7 and 8. -/
def obstruction {R : Type*} [CommRing R] (f g x y z : R) :=
  41689*f^3*x^3*y^3 + 871776*f^2*z*x^3*y^2 - 397510*f^2*x^2*y^4 -
  85440*f*g*x^3*y^3 + 986112*f*z^2*x^3*y + 1457280*f*z*x^2*y^3 -
  1772500*f*x*y^5 - 1603584*g*z*x^3*y^2 + 723840*g*x^2*y^4 -
  25657344*z^3*x^3 + 98887680*z^2*x^2*y^2 - 103286400*z*x*y^4 + 32683000*y^6

def Test (f S : K[X]) :=
  obstruction (f.coeff 1) (f.coeff 2) (S.coeff 6) (S.coeff 7) (S.coeff 8) ≠ 0

section
variable [CharP K 7]

theorem square_pass (hx : x ≠ 0) (hz : z ≠ 0) :
    obstruction a b x 0 z ≠ 0 := by
  unfold obstruction
  have hn := pow_ne_zero 3 hx
  have hm := pow_ne_zero 3 hz
  grind

theorem first_pass (hx : x ≠ 0) (ha : a ≠ 0) :
    obstruction (-a) (3*a^2) x (-2*a*x) 0 ≠ 0 := by
  unfold obstruction
  have hn := mul_ne_zero (pow_ne_zero 6 ha) (pow_ne_zero 6 hx)
  grind

set_option maxHeartbeats 1800000 in
theorem last_pass (hx : x ≠ 0) (ha : a ≠ 0) (hb : b^2 = 5*a^2) :
    obstruction (-a-b) (3*a^2-3*a*b+3*b^2) x (-a*x) (a*b*x) ≠ 0 := by
  have ht : -3*a+2*b ≠ 0 := by grind
  have hm := mul_ne_zero (mul_ne_zero (pow_ne_zero 5 ha) ht) (pow_ne_zero 6 hx)
  unfold obstruction
  grind

theorem pass [IsAlgClosed K] (q : Quartics f g L A B)
    (h0 : S.coeff 0 = 1) (h : Agree 9 (S^2) f) : Test f S := by
  have hu := q.units h0 h
  obtain ⟨T,a,t⟩ := q.split
  unfold Test
  by_cases ha : a = 0
  · subst a
    obtain ⟨x,y,_,rfl,_⟩ := square_normal q t
    have he := (square_rows h0 h).2.1
    have hz : S.coeff 8 ≠ 0 := by
      intro hz
      exact hu.hankel (by rw [he,hz];ring)
    rw [he]
    exact square_pass hu.sixth hz
  obtain ⟨b,rfl,hb⟩ := triple_normal q t ha
  obtain ⟨e₆,e₇,e₈⟩ := triple_rows h0 h
  obtain ⟨e₁,e₂,_⟩ := triple_input a b
  rw [e₁,e₂]
  rcases hb with rfl|hb
  · have he : S.coeff 7 = -2*a*S.coeff 6 := by rw [e₇,e₆]; ring
    rw [he,e₈]
    simp only [sub_zero,mul_zero,zero_pow (by decide : 8 ≠ 0),zero_pow (by decide : 2 ≠ 0),
      add_zero]
    exact first_pass hu.sixth ha
  have h₆ : S.coeff 6 = 2*a^5*(a+b) := by rw [e₆]; clear * - hb; grind
  have hk : S.coeff 7 = -a*S.coeff 6 := by rw [e₇,h₆]; clear * - hb; grind
  have hl : S.coeff 8 = a*b*S.coeff 6 := by rw [e₈,h₆]; clear * - hb; grind
  rw [hk,hl]
  exact last_pass hu.sixth ha hb

end

theorem lift_pass {R : ValuationSubring K} (φ : R →+* E) {F T : Polynomial R}
    (hf : F.map R.subtype = Good.dilate a f)
    (hs : T.map R.subtype = Good.dilate a S) (ht : Test (F.map φ) (T.map φ)) :
    Test f S := by
  unfold Test at *
  intro he
  apply ht
  have hw : obstruction (F.coeff 1) (F.coeff 2) (T.coeff 6) (T.coeff 7) (T.coeff 8) = 0 := by
    apply R.subtype_injective
    simp only [obstruction,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,
      ← coeff_map,hf,hs,coeff_dilate]
    unfold obstruction at he
    linear_combination a^42*he
  simpa only [obstruction,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,
    ← coeff_map] using congrArg φ hw

theorem tests [CharZero K] [IsAlgClosed K]
    (t : Terminal 2 3 17 3 28 P Q f g u v) (hs : Jet 1 2 10 f S) : Test f S := by
  obtain ⟨s,ht,hd⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 10) t.jet.base
  obtain ⟨R,hR⟩ := over_prime K (by decide : Nat.Prime 7)
  let F := AlgebraicClosure (IsLocalRing.ResidueField R)
  let φ := (algebraMap (IsLocalRing.ResidueField R) F).comp (IsLocalRing.residue R)
  obtain ⟨a,G,T,_,_,_,_,_,hf,hu,q,h₀,hh⟩ := Seventeen.reduce (n := 9) φ t ht (by omega)
  have hv := lift_pass φ hf hu (pass q h₀ (hh.lower (by decide)))
  unfold Test at *
  rwa [hs.unique ht 6 (by decide),hs.unique ht 7 (by decide),hs.unique ht 8 (by decide)]

end J2.SeventeenPair
