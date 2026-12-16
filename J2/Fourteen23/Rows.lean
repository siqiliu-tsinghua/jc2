module

public import J2.Fourteen23.Shape
public import J2.Good.IntegralJet
public import J2.Good.Closed
public import J2.GD.TerminalValue

/-! # The fifth, sixth and seventh coefficients of the compressed quotient -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Good

variable {K : Type*} [Field K] {f g l u : Polynomial K} {a J : K} {i : ℕ}
local notation "L" => Good.linear

theorem Special.rows [CharP K 23] [IsAlgClosed K] (h : Special f g l)
    (ht : GD.Agree 8 (u*f) g) (hi : 5 ≤ i) (hj : i < 8) : u.coeff i ≠ 0 := by
  obtain ⟨t,hn,hs⟩ := h.shape
  have hx : ∃ n : ℕ, (n = 12 ∨ n = 16) ∧ GD.Agree 8 (L t^n*f) g := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨12,.inl rfl,by rw [← pow_add]; exact GD.Agree.refl _⟩
    refine ⟨16,.inr rfl,?_⟩
    rw [GD.Agree,show L t^16*L t^9 = L t^23*L t^2 by ring,
      show L t^23 = 1+C (t^23)*X^23 by rw [Good.linear,add_pow_char,one_pow,mul_pow,map_pow],
      add_mul,one_mul,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) _
  obtain ⟨n,hn',hu⟩ := hx
  have hh := ht.trans hu.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by rw [← coeff_zero_eq_eval_zero,h.f0]; simp)] at hh
  rw [GD.Agree.coeff hh hj,ElevenFive.coeff_linear]
  refine mul_ne_zero ?_ (pow_ne_zero _ hn)
  rw [Ne,CharP.cast_eq_zero_iff K 23]
  rcases hn' with rfl|rfl <;> interval_cases i <;> decide +kernel

theorem Pure.rows [CharZero K] [IsAlgClosed K] (h : Pure f g J)
    (ht : GD.Agree 8 (u*f) g) (hi : 5 ≤ i) (hj : i < 8) : u.coeff i ≠ 0 := by
  obtain ⟨O,hp⟩ := Good.over_prime K (by decide : Nat.Prime 23)
  let := Good.closed_residue O
  let φ := IsLocalRing.residue O
  obtain ⟨a,F,G,W,_,hF,hG,hs⟩ := h.reduce φ
  have hf : F.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hF,coeff_dilate,h.f0,pow_zero,mul_one,map_one]
  obtain ⟨U,hU⟩ := quotient_jet hf 8 G
  have h₂ := hU.map φ
  rw [Polynomial.map_mul] at h₂
  have he := hU.map O.subtype
  rw [Polynomial.map_mul,hF,hG] at he
  have hh : GD.Agree 8 (dilate a u*dilate a f) (dilate a g) := by
    rw [← map_mul]
    exact GD.Agree.of_coeff fun i hi => by rw [coeff_dilate,coeff_dilate,ht.coeff hi]
  have hr := he.trans hh.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by
    rw [← coeff_zero_eq_eval_zero,coeff_dilate,h.f0]; simp)] at hr
  intro hz
  apply hs.rows h₂ hi hj
  have hx : U.coeff i = 0 := by
    apply O.subtype_injective
    rw [← coeff_map,GD.Agree.coeff hr hj,coeff_dilate,hz,zero_mul,map_zero]
  rw [coeff_map,hx,map_zero]

/-- The three moments are read at weights 0, 3 and 6. -/
theorem moment [CharZero K] [IsAlgClosed K] {A B R : K[X]} {w : ℕ}
    (h : EndForm 2 3 14 3 A B a J) (hj : J ≠ 0)
    (hi : 5 ≤ i) (ht : i < 8) (hw : 28+3*i = w+42+1)
    (hr : R.degree < 28) (hd : A ∣ X^w*B-R) : R.coeff 27 ≠ 0 := by
  obtain ⟨f,g,t⟩ := h.compress (q := 23) hj (by decide) (by decide) (by decide) rfl
  obtain ⟨b,hb,he⟩ := t.bracket
  have hp : Pure f g b := ⟨t.small.base,t.large.base,by have := t.small.low; omega,
    by have := t.large.low; omega,hb,he⟩
  obtain ⟨l,hl⟩ := quotient_jet t.small.base 8 g
  have hB : B ≠ 0 := by
    intro hh
    have := h.db
    rw [hh,natDegree_zero] at this
    contradiction
  have hc := t.small.residue_coeff (t.large.shift h.db.le w) h.da
    (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hB,natDegree_X_pow,h.db])
    (by decide) (d := i) hw t.bp (by omega) hr hd (l := l)
    (by rw [mul_comm]; exact hl.symm.lower (by omega))
  exact hc ▸ mul_ne_zero (pow_ne_zero _ t.unit) (hp.rows hl hi ht)

end J2.Fourteen23
