module

public import J2.ThreeNinetyOne.Eleven.Direction

/-! # Clearing the logarithmic derivative in the second equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

/-- The Euler logarithmic derivative of h is q/p. -/
def LogRow (h p q : K[X]) := p*GD.radial h = q*h

theorem LogRow.mul (hx : LogRow f p q) (hy : LogRow g A B) :
    LogRow (f*g) (p*A) (q*A+p*B) := by
  simp only [LogRow,GD.radial,derivative_mul] at *
  linear_combination g*A*hx+f*p*hy

theorem LogRow.trivial (h : K[X]) : LogRow h h (GD.radial h) := mul_comm _ _

theorem LogRow.power (h : K[X]) (n : ℕ) :
    LogRow (h^n) h ((n:K[X])*GD.radial h) := by
  cases n with
  | zero => simp [LogRow,GD.radial]
  | succ n =>
    rw [LogRow,GD.radial,derivative_pow,Nat.add_sub_cancel,pow_succ,GD.radial,map_natCast]
    ring

def slope (u v : K) : K[X] := C u+C v*X

def numerator (p q : K[X]) (u v : K) :=
  8*slope u v*q + ((5*C u+4*C v*X)-48*slope u v)*p

def forcing (p q : K[X]) (u v z : K) :=
  let B := numerator p q u v
  8*slope u v*(p*GD.radial B-GD.radial p*B+(q-6*p)*B)-C (2*z)*X^2*p*(q-5*p)

theorem LogRow.first (hh : LogRow h p q) (u v : K) :
    p*drift 6 1 u v h = numerator p q u v*h := by
  unfold LogRow at hh
  norm_num [drift,numerator,slope]
  linear_combination 8*(C u+C v*X)*hh

theorem LogRow.next (hh : LogRow h p q) (he : p*f = B*h) :
    p^2*GD.radial f = (p*GD.radial B-GD.radial p*B+q*B)*h := by
  have hx := congrArg derivative he
  rw [derivative_mul,derivative_mul] at hx
  unfold LogRow at hh
  simp only [GD.radial] at hh ⊢
  linear_combination X*p*hx-X*derivative p*he+B*hh

theorem LogRow.second (hh : LogRow h p q) (u v z : K) :
    p^2*secondDrive h u v z = forcing p q u v z*h := by
  have he := hh.first u v
  have hv := hh.next he
  unfold LogRow at hh
  unfold secondDrive drive₂ forcing
  rw [drift]
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,zero_sub]
  unfold slope
  linear_combination 8*(C u+C v*X)*hv-48*(C u+C v*X)*p*he-C (2*z)*X^2*p*hh

theorem short_eq (hh : Agree n f g) (df : f.natDegree < n) (dg : g.natDegree < n) :
    f = g := by
  ext i
  rcases lt_or_ge i n with hi|hi
  · exact hh.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (df.trans_le hi),coeff_eq_zero_of_natDegree_lt (dg.trans_le hi)]

theorem forcing_bound (dp : p.natDegree ≤ 4) (dq : q.natDegree ≤ 4) (u v z : K) :
    (forcing p q u v z).natDegree ≤ 10 := by
  have hs : (slope u v).natDegree ≤ 1 := by unfold slope; compute_degree
  have hb : (numerator p q u v).natDegree ≤ 5 := by
    unfold numerator
    compute_degree; omega
  have hd := (GD.radial_le _).trans hb
  have hp := (GD.radial_le _).trans dp
  unfold forcing
  dsimp only
  compute_degree; omega

theorem Response.clear (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hh : LogRow h p q) (h₀ : h.coeff 0 = 1)
    (dp : p.natDegree ≤ 4) (dq : q.natDegree ≤ 4) :
    p*(p*s-q*r) = C J*X^37*forcing p q u v z := by
  have he : Agree 49 (p*(p*s-q*r)) (C J*X^37*forcing p q u v z) := by
    have hn : h.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero,h₀]; exact one_ne_zero
    rw [Agree,← xpow_cancel hn]
    have hm := (Agree.refl (p^2)).mul hr.equation
    rw [Agree,← mul_sub] at hm
    convert hm using 1
    have hv := hh.second u v z
    unfold LogRow at hh
    linear_combination p*r*hh+C J*X^37*hv
  have ds := hr.ds
  have dr := hr.dr
  have ht := forcing_bound dp dq u v z
  apply short_eq he <;> apply Nat.lt_succ_of_le <;> compute_degree <;> omega

end J2.ThreeNinetyOne.Eleven
