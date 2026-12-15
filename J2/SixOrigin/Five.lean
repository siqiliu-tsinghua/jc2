module

public import J2.SixOrigin.Split

/-! # An early quintic gives too low an order in the third coefficient -/

@[expose] public section
noncomputable section
namespace J2.SixOrigin
open Polynomial IsLocalRing Good LogBlock Fourteen SixMark

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

open GD

section
variable {R : Type*} [CommRing R]

theorem cubic_term (a b : R) : (((1+C a*X)*(1+C b*X^5))^4).coeff 3 = 4*a^3 := by
  have hl : Agree 5 (1+C b*X^5) 1 := by
    rw [Agree,add_sub_cancel_left];exact dvd_mul_left ..
  rw [(((Agree.refl (1+C a*X)).mul hl).pow 4).coeff (by decide : 3 < 5),mul_one,
    show (1+C a*X)^4 = 1+4*C a*X+6*C a^2*X^2+4*C a^3*X^3+C a^4*X^4 by ring]
  norm_num [coeff_mul_X_pow',coeff_mul_X,coeff_one,← map_pow]

end

theorem linear (hm : A.Monic) (ha : A.natDegree = 1) :
    reflect 1 A = 1+C (A.coeff 0)*X := by
  have h₁ := hm.coeff_natDegree
  rw [ha] at h₁
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one ha.le,h₁,map_one,one_mul,
    reflect_add,reflect_one_X,reflect_C,pow_one]

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem five_outer (h : Frame s P V) (hd : red W.d = 0)
    (p : SplitAt 1 W.F W.G W.d t 5 0) : False := by
  obtain ⟨ha,hf,θ,hn,hr,hθ,h₁,_⟩ := fixed h hd p (by decide : 1+5 = 6)
    (by decide : 14+0 = 14) (by decide) (fixed_rigid (.inl ⟨rfl,rfl⟩))
  have hv : Pure ((-t)^5) W.d p.F := by
    refine ⟨p.G,p.V,?_,by rw [p.gq,pow_zero],p.piece⟩
    rw [p.fp,sub_eq_add_neg,← map_neg,add_pow_char _ _ 5,map_pow]
  let φ := proj θ 4
  have he : φ (term W.F 3) = φ (4*p.A.coeff 0^3) := by
    have hz : φ W.d = 0 :=
      vanish.mpr ((pow_dvd_pow θ (by decide : 4 ≤ 1+14)).trans hθ.dvd)
    conv_lhs => rw [term,← coeff_map,p.first]
    rw [show 6 = 1+5 by decide,reflect_mul _ _ ha.le hf.le,
      linear p.rest.first ha,Polynomial.map_pow,Polynomial.map_mul,hv.forward φ hz,
      Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,map_C,map_X,cubic_term,
      map_mul φ,map_pow φ,map_ofNat φ]
  rw [pow_one] at h₁
  obtain ⟨a,ha',hu⟩ := h₁.factor hn
  have h₄ : red (4*a^3) ≠ 0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr
      (by simpa using number_unit O (n:=4) (by decide))) (pow_ne_zero _ hu)
  have hh : LogBlock.Level (θ^3) (term W.F 3) := by
    obtain ⟨b,hb,hb'⟩ := cut_factor hr (by decide : 3 < 4) (b:=term W.F 3) (c:=4*a^3)
      (by rw [he,ha'];simp only [map_mul,map_pow,φ];ring)
    exact LogBlock.Level.of_unit (hb'.trans_ne h₄) hb
  have hl : LogBlock.Level W.d (term W.F 3^5) := by
    refine hθ.symm.trans ?_
    rw [show 1+14=3*5 by decide,pow_mul]
    exact hh.pow 5
  have he' : W.d*W.ρ^5 ∣ W.d*1 := by
    rw [mul_comm W.d,mul_one]
    exact (third h W).trans hl.rev
  have hz := (mul_dvd_mul_iff_left (W.source_ne s.ne)).mp he'
  have hm := cut_unit W.rz ((dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)).trans hz)
  simp at hm

end J2.SixOrigin
