module

public import J2.ThreeNinetyOne.Eleven.CubicGap

/-! # A second order expansion at the cubic for the two highest coefficients -/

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


def part (p q : K) := cubic p q-L 1^3

def bend (p q : K) := L 1^19+480*L 1^16*part p q

theorem part_form (p q : K) :
    part p q = C p*L 1*X^2+C q*X^3 := by
  unfold part cubic
  ring

theorem part_red (hp : Red O p 0) (hq : Red O q 0) : RedPoly O (part p q) 0 := by
  simpa only [part,sub_self] using (red_cubic hp hq).sub ((red_line (Red.one O)).pow 3)

theorem part_scaled (hp : Red O (d*p) P) (hq : Red O (d*q) Q) :
    RedPoly O (C d*part p q) (part P Q) := by
  rw [part_form,part_form,mul_add,← mul_assoc,← mul_assoc,← map_mul,← mul_assoc (C d),
    ← map_mul]
  exact ((hp.const.mul (red_line (Red.one O))).mul ((RedPoly.var O).pow 2)).add
    (hq.const.mul ((RedPoly.var O).pow 3))

theorem bend_red (hp : Red O p 0) (hq : Red O q 0) :
    RedPoly O (bend p q) (L 1^19) := by
  have ha := red_line (Red.one O)
  simpa only [bend,mul_zero,add_zero] using (ha.pow 19).add
    (((RedPoly.ofNat O 480).mul (ha.pow 16)).mul (part_red hp hq))

theorem bend_degree (p q : K) : (bend p q).natDegree ≤ 19 := by
  unfold bend part cubic linear
  compute_degree

theorem nineteen :
    ∃ u U, RedPoly O u U ∧ Agree 49 (L (1:K)^1421) (1+7*u) := by
  obtain ⟨r,R,hr,he⟩ := lift_basic (red_line (Red.one O)) (linear_zero 1)
  obtain ⟨w,W,hw,hv⟩ := affine_power (RedPoly.one O) hr 29
  rw [one_pow] at hv
  refine ⟨w,W,hw,?_⟩
  rw [← hv,show 1421 = 49*29 from rfl,pow_mul]
  exact he.pow 29

theorem linear_term (hp : Red O p 0) (hq : Red O q 0) {u : K[X]}
    (hu : Agree 49 (L (1:K)^1421) (1+7*u)) :
    ∃ v V, RedPoly O v V ∧ Agree 49 (cubic p q^480)
      ((1+7*u)*bend p q+part p q^2*v) := by
  obtain ⟨v,hv,he⟩ := taylor ((red_line (Red.one O)).pow 3) (part_red hp hq) 480
  rw [show L (1:K)^3+part p q = cubic p q by unfold part; ring] at he
  norm_num only [Nat.cast_ofNat,show 480-1 = 479 from rfl] at he
  refine ⟨_,_,hv,?_⟩
  rw [he,show (L (1:K)^3)^480+480*(L 1^3)^479*part p q = L 1^1421*bend p q by
    unfold bend; ring]
  exact (hu.mul (Agree.refl _)).add (Agree.refl _)

def rest (p q : K) (u v r w : K[X]) :=
  481*(7*u*bend p q+part p q^2*v)*r+r^2*w

theorem high_rest (hg : RedPoly O g (L 1^3)) (hp : Red O p 0) (hq : Red O q 0)
    (dg : g.natDegree ≤ 27) {u : K[X]}
    (hu : Agree 49 (L (1:K)^1421) (1+7*u)) :
    ∃ v w V, RedPoly O v V ∧
      RedPoly O w (((481:ℕ).choose 2:Polynomial (ResidueField O))*(L 1^3)^479) ∧
      ∀ i, 47 ≤ i → i ≤ 48 → (g^481).coeff i = (cubic p q^481).coeff i +
        (rest p q u v (g-cubic p q) w).coeff i := by
  let r := g-cubic p q
  have hr : RedPoly O r 0 := by simpa only [sub_self] using hg.sub (red_cubic hp hq)
  obtain ⟨w,hw,he⟩ := taylor (red_cubic hp hq) hr 481
  obtain ⟨v,V,hv,ht⟩ := linear_term hp hq hu
  rw [show cubic p q+r = g by unfold r; ring] at he
  norm_num only [Nat.cast_ofNat,show 481-1 = 480 from rfl] at he
  refine ⟨v,w,V,hv,hw,?_⟩
  intro i hi hi'
  have hd : r.natDegree ≤ 27 := (natDegree_sub_le _ _).trans
    (max_le dg (by unfold cubic linear; compute_degree; decide))
  have hl : (481*bend p q*r).natDegree < i := by
    have hb := bend_degree p q
    apply lt_of_le_of_lt (b:=46) _ (by omega)
    compute_degree; omega
  have hc := (((Agree.refl 481).mul ht).mul (Agree.refl r)).coeff (by omega : i < 49)
  rw [he,coeff_add,coeff_add,hc,
    show 481*((1+7*u)*bend p q+part p q^2*v)*r =
      481*bend p q*r+481*(7*u*bend p q+part p q^2*v)*r by ring,
    coeff_add,coeff_eq_zero_of_natDegree_lt hl,zero_add,add_assoc,rest,coeff_add]

theorem scale_rest {u v : K[X]} {U V : Polynomial (ResidueField O)}
    (hu : RedPoly O u U) (hv : RedPoly O v V) (hw : RedPoly O w W)
    (hp : Red O p 0) (hq : Red O q 0) (hd : Red O (d*7) a)
    (he : RedPoly O (C d*part p q^2) F)
    (hr : RedPoly O (C d*r) G) (hr' : RedPoly O (C e*r) R) :
    RedPoly O (C (d*e)*rest p q u v r w)
      (481*(C a*U*L 1^19+F*V)*R+G*R*W) := by
  have hz := (((RedPoly.ofNat O 481).mul (((hd.const.mul hu).mul (bend_red hp hq)).add
    (he.mul hv))).mul hr').add ((hr.mul hr').mul hw)
  convert hz using 1
  simp only [rest,map_mul,map_ofNat]
  ring

theorem Basis.shrink (x : Basis O t p q E P Q)
    (hr : RedPoly O (C (t⁻¹^21)*r) R) (hi : i < 21) :
    RedPoly O (C (t⁻¹^i)*r) 0 := by
  have ht := x.nz
  have hh := (x.small.pow (21-i)).const.mul hr
  rw [zero_pow (by omega : 21-i ≠ 0),map_zero,zero_mul,← mul_assoc,← map_mul,
    show t^(21-i)*t⁻¹^21 = t⁻¹^i by rw [pow_sub₀ _ ht hi.le,inv_pow,inv_pow]; field_simp] at hh
  exact hh

theorem Basis.part_small (x : Basis O t p q E P Q) :
    RedPoly O (C (t⁻¹^3)*part p q^2) 0 := by
  have ht := x.nz
  have hq := x.small.mul x.right
  rw [zero_mul,show t*(t⁻¹^3*q) = t⁻¹^2*q by field_simp] at hq
  have hh := x.small.const.mul ((part_scaled x.left hq).pow 2)
  rw [map_zero,zero_mul,mul_pow,← mul_assoc,← map_pow,← map_mul,
    show t*(t⁻¹^2)^2 = t⁻¹^3 by field_simp] at hh
  exact hh

theorem Basis.rest_small {u v : K[X]} {U V : Polynomial (ResidueField O)}
    (x : Basis O t p q E P Q)
    (hu : RedPoly O u U) (hv : RedPoly O v V) (hw : RedPoly O w W)
    (hp : Red O p 0) (hq : Red O q 0) (hr : RedPoly O (C (t⁻¹^21)*r) R) :
    RedPoly O (C (t⁻¹^24)*rest p q u v r w) 0 := by
  have ht := x.nz
  have hz := (x.small.pow 18).mul x.seven
  rw [zero_pow (by decide : 18 ≠ 0),zero_mul,
    show t^18*(t⁻¹^21*7) = t⁻¹^3*7 by field_simp] at hz
  simpa only [← pow_add,show 3+21 = 24 from rfl,map_zero,zero_mul,add_zero,mul_zero] using
    scale_rest hu hv hw hp hq hz x.part_small (x.shrink hr (by decide : 3 < 21)) hr

end DoublePlus

end J2.ThreeNinetyOne.Eleven
