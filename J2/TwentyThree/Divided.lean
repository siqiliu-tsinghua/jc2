module

public import J2.Good.Contract
public import J2.Good.OrderPower
public import J2.GD.Jet.Agree

/-! # Dividing the Euler identities at the first multiple of nineteen -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Good GD

scoped instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The two rows for which the integer 19 must be cancelled before reduction. -/
structure Divided {R : Type*} [CommRing R] (f g l : Polynomial R) : Prop where
  row : 2*(f^2*g^16).coeff 19 + (X*derivative g*l*g^16).coeff 19 = 3*(l*g^17).coeff 19
  power : (X*derivative g*g^18).coeff 19 = (g^19).coeff 19

theorem divided {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    (φ : R →+* S) {f g l : Polynomial R} (h : Balance 3 2 38 f g l) :
    Divided (f.map φ) (g.map φ) (l.map φ) := by
  have hp : (19:ℕ) ≠ 0 := by decide
  have he : X*derivative (l*g^17) =
      (↑(19:ℕ):Polynomial R)*(2*(f^2*g^16)+X*derivative g*l*g^16-2*(l*g^17)) := by
    have hw := h.second
    norm_num [bracket] at hw
    rw [derivative_mul,derivative_pow,C_eq_natCast]
    norm_num
    linear_combination g^16*hw
  have ha := congrArg (fun p : S[X] => p.coeff 1) (contract_euler φ hp he)
  have hb := congrArg (fun p : S[X] => p.coeff 1) (contract_power_euler φ hp g)
  simp only [euler_coeff,coeff_contract hp,one_mul,Nat.cast_one,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_ofNat,
    map_X,← derivative_map,coeff_sub,coeff_add,coeff_ofNat_mul] at ha hb
  exact ⟨by linear_combination -ha,hb.symm⟩

variable {K : Type*} [Field K] [CharP K 19] {f g l A B : Polynomial K}

omit [CharP K 19] in
theorem at_one (u v : K[X]) :
    (u*v).coeff 1 = u.coeff 0*v.coeff 1 + u.coeff 1*v.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => u.coeff i*v.coeff j)]
  simp [Finset.sum_range_succ]

theorem times_nineteen (u : K[X]) (hv : B.coeff 0 = 1) :
    (u*B^19).coeff 19 = u.coeff 19+u.coeff 0*(B.coeff 1)^19 := by
  have hp : (19:ℕ) ≠ 0 := by decide
  have he := congrArg (fun p : K[X] => p.coeff 1) (contract_mul_power hp u B)
  simp only [at_one,coeff_contract hp,coeff_map,hv,map_one,one_mul,zero_mul,mul_one,
    frobenius_def] at he
  linear_combination he

theorem nineteen_power (u : K[X]) : (u^19).coeff 19 = (u.coeff 1)^19 := by
  have hp : (19:ℕ) ≠ 0 := by decide
  have he := congrArg (fun p : K[X] => p.coeff 1) (contract_power hp u)
  simpa only [coeff_contract hp,one_mul,coeff_map,frobenius_def] using he

theorem Divided.test (h : Divided f g l) (hp : Balance 3 2 38 f g l)
    (hj : Agree 38 (g^2) (f^3)) (hb : B.coeff 0 = 1) (he : g^2 = l*B^19) :
    2*(f^7).coeff 19 = (f.coeff 1)^19-3*(B.coeff 1)^19 := by
  have ht : 2*(g.coeff 1)^19 = 3*(f.coeff 1)^19 := by
    have ha := hj.coeff (by decide : 1 < 38)
    rw [sq,pow_succ,sq] at ha
    rw [at_one,at_one,at_one,show (f*f).coeff 0 = 1 by
      simp only [coeff_zero_eq_eval_zero,eval_mul]; rw [← coeff_zero_eq_eval_zero,hp.f0,one_mul],
      hp.f0,hp.g0] at ha
    have hc : 2*g.coeff 1 = 3*f.coeff 1 := by linear_combination ha
    simpa only [map_mul,map_ofNat,frobenius_def] using congrArg (frobenius K 19) hc
  have hu := ((Agree.refl (f^2)).mul (hj.pow 8)).coeff (by decide : 19 < 38)
  rw [show (g^2)^8 = g^16 by ring,show f^2*(f^3)^8 = f^7*f^19 by ring,
    times_nineteen _ hp.f0,unit_origin_pow hp.f0 7,one_mul] at hu
  have hv := times_nineteen (l*g^17) hb
  rw [show l*g^17*B^19 = g^19 by rw [mul_right_comm,← he]; ring,nineteen_power,
    coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,hp.l0,
    ← coeff_zero_eq_eval_zero,hp.g0,one_pow,one_mul,one_mul] at hv
  have hw := times_nineteen (X*derivative g*l*g^16) hb
  rw [show X*derivative g*l*g^16*B^19 = X*derivative g*g^18 by
    rw [mul_right_comm,mul_assoc _ l,← he]; ring,h.power,nineteen_power,
    coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_mul,eval_X,zero_mul,zero_mul,
    zero_mul,zero_mul,add_zero] at hw
  linear_combination h.row - 2*hu - 3*hv + hw + ht

end J2.TwentyThree
