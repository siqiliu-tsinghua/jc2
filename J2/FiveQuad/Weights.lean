module

public import J2.FiveQuad.Guard
public import J2.LightJet.Focus

/-! # The two quintics and their three balanced products -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {p q : K}

/-- Two positions are assigned to a and three to b. Swapping a and b
gives the adjacent weight. -/
def fifth (z p q a b : K) :=
  line a^2*line b^3+MvPolynomial.C (-5*z*p)*(x K*(line a*line b^2))+
    MvPolynomial.C (5*z^2*(p^2-z*q))*(x K^2*line b)+MvPolynomial.C (-z^5)

def ten (z p q a b : K) := fifth z p q a b*fifth z p q b a
def sixteen (z p q a b : K) := ten z p q a b*(fifth z p q a b*line a)
def last (z p q a b : K) := ten z p q a b*ten z p q a b*(line a*line b)

theorem fifth_guard (z p q a b : K) : Guard a b 2 3 (fifth z p q a b) := by
  have ha := guard_line a b
  have hb := (guard_line b a).flip
  have hx := guard_x a b
  have ht := ((ha.mul ha).mul ((hb.mul hb).mul hb)).add
    ((hx.mul (ha.mul (hb.mul hb))).scale (-5*z*p))
  have hh := (ht.add (((hx.mul hx).mul hb).scale (5*z^2*(p^2-z*q)))).add
    ((guard_one a b).scale (-z^5))
  simpa only [fifth,pow_succ,pow_zero,one_mul,mul_one] using hh

theorem ten_guard (z p q a b : K) : Guard a b 5 5 (ten z p q a b) :=
  (fifth_guard z p q a b).mul (fifth_guard z p q b a).flip

theorem sixteen_guard (z p q a b : K) : Guard a b 8 8 (sixteen z p q a b) :=
  (ten_guard z p q a b).mul ((fifth_guard z p q a b).mul (guard_line a b))

theorem last_guard (z p q a b : K) : Guard a b 11 11 (last z p q a b) :=
  ((ten_guard z p q a b).mul (ten_guard z p q a b)).mul
    ((guard_line a b).mul (guard_line b a).flip)

theorem last_kills (z p q a b : K) : Kills 13 (center 0 (last z p q a b)) := by
  intro α β T
  let π := (zoom 13 1 (K := K)).comp ((subst (x K) (translate α β T)).comp (center 0))
  have hl (t : K) : x K ∣ π (line t) := by
    apply x_dvd
    simp [π,zoom_border (by decide : 0 < 13) (by decide : 0 < 1),translate,
      center,line]
  change x K^2 ∣ π (last z p q a b)
  rw [last,map_mul,map_mul π (line a),sq]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (hl a) (hl b)) _

end J2.FiveQuad
