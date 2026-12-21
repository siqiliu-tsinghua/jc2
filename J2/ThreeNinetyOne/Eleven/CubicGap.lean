module

public import J2.Good.ProjectivePair
public import J2.ThreeNinetyOne.Eleven.Quadratic
public import J2.ThreeNinetyOne.Eleven.CubicScale
public import J2.ThreeNinetyOne.Eleven.SeventhJets

/-! # Control of the coefficients above degree three -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


theorem Basis.lower (x : Basis O t p q E P Q) (hp : Red O p 0) (hq : Red O q 0)
    (hd : Red O (d*t^21) 0) (hi : 23 ≤ i) (hi' : i ≤ 48) :
    Red O (d*(cubic p q^481).coeff i) 0 := by
  rw [cubic_coeff p q (by omega),Finset.mul_sum]
  apply red_sum_zero
  intro a ha
  have ht := x.nz
  by_cases hl : size a ≤ 22
  · obtain ⟨l,he⟩ := low_orders i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) a ((mem_triangle a).mpr hl)
    have hh := (((hd.mul x.seven).mul (Red.nat O l)).mul (hp.pow a.1)).mul (hq.pow a.2)
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    simp only [zero_mul] at hh
    convert hh using 1
    field_simp
  have hh := (((hd.mul (x.small.pow (size a-21))).mul (Red.nat O (entry 481 i a))).mul
    (x.left.pow a.1)).mul (x.right.pow a.2)
  simp only [zero_mul] at hh
  rw [mul_assoc d (t^21),← pow_add,Nat.add_sub_of_le (by omega : 21 ≤ size a),
    size,pow_add,pow_mul,pow_mul] at hh
  convert hh using 1
  simp only [mul_pow,inv_pow]
  field_simp

variable [CharP (ResidueField O) 7]

theorem injective_high (hR : R.natDegree ≤ 27) (hl : X^4 ∣ R)
    (he : ∀ i, 23 ≤ i → i ≤ 46 →
      (((481:ℕ):Polynomial (ResidueField O))*(L 1^3)^480*R).coeff i = 0) : R = 0 := by
  let A := L (1:ResidueField O)
  let u : Polynomial (ResidueField O) := (481:ℕ)
  have hu : u ≠ 0 := by
    have hn : ((481:ℕ):ResidueField O) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff _ 7]
      decide
    simpa only [map_natCast] using C_ne_zero.mpr hn
  have ha : A.natDegree = 1 := by
    simp [A,linear,add_comm (1:Polynomial (ResidueField O))]
  have ht : Agree 49 (A^49) 1 := by
    rw [Agree,show A^49 = 1+C ((1:ResidueField O)^49)*X^49 from line_pow _,
      add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hw : Agree 49 (u*(A^3)^480*R) (u*A^19*R) := by
    rw [← pow_mul,show 3*480 = 19+49*29 from rfl,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using ((Agree.refl u).mul
      ((Agree.refl (A^19)).mul (ht.pow 29))).mul (Agree.refl R)
  by_contra hr
  have hx : A^19 ≠ 0 := pow_ne_zero 19 (linear_ne _)
  have hd : (u*A^19*R).natDegree = 19+R.natDegree := by
    rw [natDegree_mul (mul_ne_zero hu hx) hr,natDegree_mul hu hx,natDegree_pow,ha]
    simp [u]
  have ht' := natDegree_le_of_dvd hl hr
  rw [natDegree_X_pow] at ht'
  apply leadingCoeff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu hx) hr)
  rw [← coeff_natDegree,← hw.coeff (by omega)]
  exact he _ (by omega) (by omega)

theorem Basis.no_loss (x : Basis O t p q E P Q)
    (hg : RedPoly O g (L 1^3)) (hp : Red O p 0) (hq : Red O q 0)
    (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (he : Agree 4 g (cubic p q)) (hu : Agree 49 (g^481) (f+343*w))
    (hw : RedPoly O w W) (hd : Red O (d*t^21) 0)
    (hR : RedPoly O (C d*(g-cubic p q)) R) : R = 0 := by
  have hr := red_scaled_pow hg (red_cubic hp hq) hR 481
  apply injective_high
  · apply hR.degree
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le dg ?_))
    unfold cubic linear
    compute_degree; decide
  · apply X_pow_dvd_iff.mpr
    intro i hi
    apply (hR.coeff i).of_eq_zero
    rw [coeff_C_mul,coeff_sub,he.coeff hi,sub_self,mul_zero]
  intro i hi hi'
  have hh := (hr.coeff i).add (x.lower hp hq hd hi (by omega))
  rw [add_zero] at hh
  have hz := ((hd.mul x.seven).mul (Red.ofNat O 49)).mul (hw.coeff i)
  simp only [zero_mul] at hz
  apply hh.eq hz
  have ht := x.nz
  rw [coeff_C_mul,coeff_sub,hu.coeff (by omega),coeff_add,
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),← map_ofNat C 343,coeff_C_mul]
  field_simp
  ring

omit [CharP (ResidueField O) 7] in
theorem bound_poly [IsAlgClosed K] (hc : c ≠ 0) (r : K[X])
    (he : ∀ d R, Red O (d*c) 0 → RedPoly O (C d*r) R → R = 0) :
    ∃ R, RedPoly O (C c⁻¹*r) R := by
  obtain ⟨d,e,P,Q,hd,he',hP,hQ,ha⟩ :=
    projective_pair (residue O) hc r 0
  have hj : Red O (d*c) (residue O e) := ⟨e,he',rfl⟩
  have hr : RedPoly O (C d*r) (P.map (residue O)) := ⟨P,hP,rfl⟩
  have hn : residue O e ≠ 0 := by
    intro hz
    rw [hz] at hj
    rcases ha with ha|ha|ha
    · exact ha hz
    · exact ha (he _ _ hj hr)
    have hq := (show RedPoly O (C d*0) (Q.map (residue O)) from ⟨Q,hQ,rfl⟩)
    exact ha (hq.eq ((RedPoly.one O).sub (RedPoly.one O)) (by ring) |>.trans (sub_self _))
  have hu := (hj.inv hn).const.mul hr
  rw [← mul_assoc,← map_mul,show (d*c)⁻¹*d = c⁻¹ by field_simp] at hu
  exact ⟨_,hu⟩

theorem Basis.bound [IsAlgClosed K] (x : Basis O t p q E P Q)
    (hg : RedPoly O g (L 1^3)) (hp : Red O p 0) (hq : Red O q 0)
    (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (he : Agree 4 g (cubic p q)) (hu : Agree 49 (g^481) (f+343*w))
    (hw : RedPoly O w W) :
    ∃ R, RedPoly O (C (t⁻¹^21)*(g-cubic p q)) R := by
  rw [inv_pow]
  exact bound_poly (pow_ne_zero 21 x.nz) _ fun _ _ => x.no_loss hg hp hq df dg he hu hw

end DoublePlus

end J2.ThreeNinetyOne.Eleven
