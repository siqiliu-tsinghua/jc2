module

public import J2.Fifteen37.Proof
public import J2.Good.IntegralJet
public import J2.Good.Closed
public import J2.GD.TerminalValue

/-! # Nonvanishing of the two local Hankel minors -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Good Check

variable {K : Type*} [Field K] {f g l u : K[X]} {a b t J : K}
    {i j k n : ℕ}
local notation "L" => Good.linear

theorem minor_eq (h : GD.Agree 12 u f) (hi : i ≤ 9) : minor u i = minor f i := by
  rw [minor,minor,h.coeff (show i < 12 by omega),h.coeff (show i+2 < 12 by omega),
    h.coeff (show i+1 < 12 by omega)]

theorem minor_quot (hf : f.coeff 0 = 1) (hu : GD.Agree 12 (u*f) g)
    (ht : GD.Agree 12 (l*f) g) (hi : i ≤ 9) : minor u i = minor l i := by
  have hh := hu.trans ht.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by rw [← coeff_zero_eq_eval_zero,hf]; simp)] at hh
  exact minor_eq hh hi

section
variable [CharP K 37]

theorem frobenius (a : K) (g : K[X]) : GD.Agree 12 (L a^37*g) g := by
  rw [GD.Agree,Good.linear,add_pow_char,one_pow,mul_pow,add_mul,one_mul,
    add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) _

theorem row_ne (hf : f.coeff 0 = 1) (h : Shape f g)
    (hu : GD.Agree 12 (u*f) g) (hi : i = 8 ∨ i = 9) : minor u i ≠ 0 := by
  have h9 : i ≤ 9 := by omega
  intro hz
  cases h with
  | @negative a ha =>
    rw [minor_quot hf hu (l := L a^19) (by rw [← pow_succ]; exact .refl _) h9] at hz
    have ht : Zeroes (test a 0) [det 19 0 i] := by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,det_read,pow_zero,mul_one,hz]
    have hm : value (test a 0) 2 = 0 := by
      rcases hi with rfl|rfl
      · exact ht.modPower neg8
      exact ht.modPower neg9
    rw [value_prime _ (by decide : Nat.Prime 2)] at hm
    exact ha hm
  | @positive a b ha hp =>
    rw [minor_quot hf hu (l := L a^25*L b) (by
      convert frobenius a (L a*L b^3) using 1
      ring) h9] at hz
    have ht := solutions hp hz
    have hm : value (test a b) 2 = 0 := by
      rcases hi with rfl|rfl
      · exact ht.modPower test1_8
      exact ht.modPower test1_9
    rw [value_prime _ (by decide : Nat.Prime 2)] at hm
    exact ha hm
  | @mixed a b ha hb hp =>
    rw [minor_quot hf hu (l := L a^25*L b^19) (by
      convert frobenius a (L a*L b^20) using 1
      ring) h9] at hz
    have ht := solutions' hp hz
    have hm : value (test a b) 6 = 0 := by
      rcases hi with rfl|rfl
      · exact ht.modPower test19_8
      exact ht.modPower test19_9
    rw [show 6 = 2*3 by decide,value_mul,value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3)] at hm
    exact mul_ne_zero ha hb hm

end

theorem minor_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (U : R[X]) (i : ℕ) : minor (U.map φ) i = φ (minor U i) := by
  rw [minor,minor,coeff_map,coeff_map,coeff_map,map_sub,map_mul,map_mul]

theorem minor_dilate (a : K) (u : K[X]) (i : ℕ) :
    minor (dilate a u) i = minor u i * a^(i+i+2) := by
  rw [minor,minor,coeff_dilate,coeff_dilate,coeff_dilate]
  ring

theorem rows [CharZero K] [IsAlgClosed K] {A B : K[X]}
    (t : GD.Terminal 2 3 15 2 37 A B f g a J)
    (ht : GD.Agree 12 (u*f) g) (hi : i = 8 ∨ i = 9) : minor u i ≠ 0 := by
  obtain ⟨j,hj,heq⟩ := t.bracket
  obtain ⟨O,hp⟩ := Good.over_prime K (by decide : Nat.Prime 37)
  let := Good.closed_residue O
  let φ := IsLocalRing.residue O
  obtain ⟨d,F,G,W,_,hF,hG,hs⟩ := PrimeCorner.reduce (m := 3) (n := 2)
    (p := 37) (d := 15) (e := 22) (w := 8) (v := 34)
    (by decide) (by decide) rfl (by decide) t.small.base t.large.base
    (by have := t.small.low; omega) (by have := t.large.low; omega) (by decide) hj heq φ
  have hf : F.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hF,coeff_dilate,t.small.base,pow_zero,mul_one,map_one]
  obtain ⟨U,hU⟩ := quotient_jet hf 12 G
  have h₂ := hU.map φ
  rw [Polynomial.map_mul] at h₂
  have he := hU.map O.subtype
  rw [Polynomial.map_mul,hF,hG] at he
  have hh : GD.Agree 12 (dilate d u*dilate d f) (dilate d g) := by
    rw [← map_mul]
    exact GD.Agree.of_coeff fun i hi => by rw [coeff_dilate,coeff_dilate,ht.coeff hi]
  have hr := minor_quot (by rw [coeff_dilate,t.small.base,pow_zero,mul_one]) he hh
    (show i ≤ 9 by omega)
  intro hz
  apply row_ne hs.f0 (Special.shape hs) h₂ hi
  have hx : minor U i = 0 := by
    apply O.subtype_injective
    rw [← minor_map,hr,minor_dilate,hz,zero_mul,map_zero]
  rw [minor_map,hx,map_zero]

end J2.Fifteen37
