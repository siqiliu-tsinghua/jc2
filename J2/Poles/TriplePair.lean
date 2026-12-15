module

public import J2.Poles.TripleLaw
public import J2.Poles.Angle

/-! # The two leading residues of a 3:4 triple point

The residue v of B/A and the residue w of A³/B satisfy 4uvw = -J.
Combined with the fifth-power identity this prevents opposite pairs.
-/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {J u v w b : K}
  {A B R S : Polynomial K} {P Q U V : Plane K} {m n k i N : ℕ}

def TwinLaw (J v w : K) : Prop :=
  ∃ u : K, u ≠ 0 ∧ TripleLaw J u v ∧ 4*u*v*w = -J

theorem TwinLaw.ne (h : TwinLaw J v w) (hj : J ≠ 0) : v ≠ 0 := by
  obtain ⟨_,_,hp,_⟩ := h
  exact hp.ne hj

theorem TwinLaw.opposite (h : TwinLaw J v w) (hj : J ≠ 0)
    (h' : TwinLaw J (-v) (-w)) : False := by
  have hv := h.ne hj
  obtain ⟨u,hu,ht,he⟩ := h
  obtain ⟨a,_,ht',he'⟩ := h'
  have hw : w ≠ 0 := by intro e; simp [e,hj] at he
  have ha : a = u := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) hv) hw)
    linear_combination he'-he
  subst a
  unfold TripleLaw at ht ht'
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (120:K) ≠ 0) hj)
    (pow_ne_zero 2 hu)) (pow_ne_zero 5 hv)
  linear_combination ht-ht'

namespace Triple

def remainder (u v b : K) :=
  C (7*b^2*u^3-27*b*u^4*v^2+30*u^5*v^4)*X^11+
  C (21*b^2*u^2*v-80*b*u^3*v^3+90*u^4*v^5)*X^7+
  C (9*b^3-40*b^2*u*v^2+60*b*u^2*v^4-20*u^3*v^6)*X^3

theorem remainder_dvd
    (hA : A = C (u^3)*X^9+C (3*v*u^2)*X^5+C b*X^1)
    (hB : 3*B = C (3*u^4)*X^12+C (12*v*u^3)*X^8+C (4*b*u+6*v^2*u^2)*X^4+
      C (4*v*(b-v^2*u))*X^0) :
    B ∣ 9*A^3-remainder u v b := by
  let L := C (9*u^5)*X^15+C (45*u^4*v)*X^11+C (15*b*u^2+45*u^3*v^2)*X^7+
    C (30*b*u*v-15*u^2*v^3)*X^3
  refine ⟨L,?_⟩
  apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
  rw [← mul_assoc,hB,hA]
  simp only [remainder,L,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem read (h : B.natDegree = 12) (hu : u ≠ 0)
    (ht : 2*b^2-12*b*v^2*u+15*v^4*u^2 = 0) (hj : J = -(4/3)*v*b*(b-v^2*u))
    (hr : B ∣ 9*A^3-remainder u v b)
    (hs : S.degree < 12) (hw : S.coeff 11 = w*u^4) (hd : B ∣ A^3-S) :
    4*u*v*w = -J := by
  have hv : B ∣ 9*S-remainder u v b := by
    convert dvd_sub hr (dvd_mul_of_dvd_right hd 9) using 1
    ring
  have hz : 9*S-remainder u v b = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hv hn
    have hh' : (9*S-remainder u v b).natDegree < 12 := by
      apply (natDegree_lt_iff_degree_lt hn).mpr
      apply (degree_lt_iff_coeff_zero _ 12).mpr
      intro i hi
      simp only [coeff_sub,coeff_ofNat_mul,(degree_lt_iff_coeff_zero S 12).mp hs i hi,
        remainder,coeff_add,coeff_C_mul_X_pow]
      split_ifs <;> first | omega | ring
    omega
  have hh := congrArg (fun f : Polynomial K => f.coeff 11) hz
  simp only [coeff_sub,coeff_ofNat_mul,hw,remainder,coeff_add,coeff_C_mul_X_pow,coeff_zero] at hh
  norm_num at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 hu)
  linear_combination (4*v/9)*hh+(8*v*u^3/9)*ht+u^3*hj

theorem presentation (h : EndForm 3 4 3 4 A B u (4*J)) (hu : u ≠ 0)
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (hv : A ∣ B-R) :
    Parameters J u v (A.coeff 5) (A.coeff 1) (B.coeff 8) (B.coeff 4) (B.coeff 0) ∧
      A = C (u^3)*X^9+C (3*v*u^2)*X^5+C (A.coeff 1)*X^1 ∧
      3*B = C (3*u^4)*X^12+C (12*v*u^3)*X^8+C (4*A.coeff 1*u+6*v^2*u^2)*X^4+
        C (4*v*(A.coeff 1-v^2*u))*X^0 := by
  have hag (i : ℕ) (hi : i ≤ 9) (h₁ : i ≠ 1) (h₅ : i ≠ 5) (h₉ : i ≠ 9) :
      A.coeff i = 0 := h.first i hi (by omega)
  have hbg (i : ℕ) (hi : i ≤ 12) (h₀ : i ≠ 0) (h₄ : i ≠ 4) (h₈ : i ≠ 8) (h₁₂ : i ≠ 12) :
      B.coeff i = 0 := h.second i hi (by omega)
  have p := shape hu h.da h.db hag hbg h.leadA h.leadB (by simpa using h.eqn) hd hr hv
  have ha : A.coeff 9 = u^3 := h.leadA
  have hb : B.coeff 12 = u^4 := h.leadB
  refine ⟨p,?_,?_⟩
  · ext i
    simp only [coeff_add,coeff_C_mul_X_pow]
    by_cases h₉ : i = 9
    · subst i; norm_num [ha]
    by_cases h₅ : i = 5
    · subst i; norm_num [p.a₅]
    by_cases h₁ : i = 1
    · subst i; norm_num
    have hx : A.coeff i = 0 := by
      rcases le_or_gt i 9 with hi|hi
      · exact hag i hi h₁ h₅ h₉
      · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hi)
    simp [hx,h₁,h₅,h₉]
  · ext i
    simp only [coeff_ofNat_mul,coeff_add,coeff_C_mul_X_pow]
    by_cases h₁₂ : i = 12
    · subst i; norm_num [hb]
    by_cases h₈ : i = 8
    · subst i; norm_num [p.b₈]; ring
    by_cases h₄ : i = 4
    · subst i; norm_num [p.b₄]; ring
    by_cases h₀ : i = 0
    · subst i; norm_num [p.b₀]; ring
    have hx : B.coeff i = 0 := by
      rcases le_or_gt i 12 with hi|hi
      · exact hbg i hi h₀ h₄ h₈ h₁₂
      · exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hi)
    simp [hx,h₀,h₄,h₈,h₁₂]

theorem paired (h : EndForm 3 4 3 4 A B u (4*J)) (hu : u ≠ 0)
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (hv : A ∣ B-R)
    (hs : S.degree < 12) (hw : S.coeff 11 = w*B.coeff 12) (hg : B ∣ A^3-S) :
    TwinLaw J v w := by
  obtain ⟨p,hA,hB⟩ := presentation h hu hd hr hv
  rw [h.leadB] at hw
  exact ⟨u,hu,p.law,read h.db hu p.quad p.source (remainder_dvd hA hB) hs hw hg⟩

end Triple
end J2.Poles
