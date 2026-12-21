module

public import J2.ThreeNinetyOne.Eleven.NoCentral

/-! # Keeping the leading terms below seven in the noncentral chart -/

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


/-- Congruence modulo seven in the truncated valuation ring. -/
def ModSeven (O : ValuationSubring K) (f g : K[X]) : Prop :=
  ∃ r R, RedPoly O r R ∧ Agree 49 f (g+7*r)

theorem ModSeven.mul (he : ModSeven O f g) (ha : RedPoly O h H) :
    ModSeven O (h*f) (h*g) := by
  obtain ⟨r,R,hr,hf⟩ := he
  refine ⟨_,_,ha.mul hr,?_⟩
  rw [show h*g+7*(h*r) = h*(g+7*r) by ring]
  exact (Agree.refl h).mul hf

theorem ModSeven.pow (he : ModSeven O f g) (hg : RedPoly O g G) (n : ℕ) :
    ModSeven O (f^n) (g^n) := by
  obtain ⟨r,R,hr,hf⟩ := he
  obtain ⟨w,W,hw,hh⟩ := affine_power hg hr n
  exact ⟨_,_,hw,hh ▸ hf.pow n⟩

theorem ModSeven.radial (he : ModSeven O f g) :
    ModSeven O (GD.radial f) (GD.radial g) := by
  obtain ⟨r,R,hr,hf⟩ := he
  refine ⟨_,_,hr.radial,?_⟩
  rw [show GD.radial g+7*GD.radial r = GD.radial (g+7*r) by
    simp [GD.radial,derivative_mul]; ring]
  exact hf.radial

theorem ModSeven.trans (he : ModSeven O f g) (hm : ModSeven O g h) :
    ModSeven O f h := by
  obtain ⟨r,R,hr,hf⟩ := he
  obtain ⟨s,S,hs,hg⟩ := hm
  refine ⟨_,_,hs.add hr,?_⟩
  rw [show h+7*(s+r) = h+7*s+7*r by ring]
  exact hf.trans (hg.add (Agree.refl _))

theorem ModSeven.symm (he : ModSeven O f g) : ModSeven O g f := by
  obtain ⟨r,R,hr,hf⟩ := he
  refine ⟨_,_,hr.neg,?_⟩
  have ha := hf.symm.add (Agree.refl (7*(-r)))
  rwa [show g+7*r+7*(-r) = g by ring] at ha

theorem ModSeven.congr (he : ModSeven O f g) (hm : Agree 49 h f) :
    ModSeven O h g := by
  obtain ⟨r,R,hr,hf⟩ := he
  exact ⟨_,_,hr,hm.trans hf⟩

theorem shifted_power (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) (he : 5*n = m+49*k) :
    ModSeven O (h^m) (g^n) := by
  obtain ⟨r,R,hr,hf⟩ := lift_basic (hh.pow k) (unit_origin_pow h₀ k)
  apply ModSeven.symm
  refine ⟨_,_,(hh.pow m).mul hr,?_⟩
  apply (hg.symm.pow n).trans
  rw [← pow_mul,he,pow_add,mul_comm 49,pow_mul,
    show h^m+7*(h^m*r) = h^m*(1+7*r) by ring]
  exact (Agree.refl _).mul hf

theorem root_forms [CharZero K] (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) (hp : Red O p 0) (hq : Red O q 0)
    (hr : RedPoly O (C (7:K)⁻¹*(g-cubic p q)) R) :
    ModSeven O h (cubic p q^59) ∧ ModSeven O (h^7) (cubic p q^70) ∧
      ModSeven O (5*(h^6*GD.radial h)) (cubic p q^69*GD.radial (cubic p q)) := by
  have he : ModSeven O g (cubic p q) := by
    refine ⟨_,_,hr,?_⟩
    rw [show cubic p q+7*(C (7:K)⁻¹*(g-cubic p q)) = g by
      rw [← mul_assoc,← map_ofNat C 7,← map_mul,mul_inv_cancel₀ (by norm_num),
        map_one,one_mul]; ring]
    exact Agree.refl _
  have ht {n m k : ℕ} (hn : 5*n = m+49*k) : ModSeven O (h^m) (cubic p q^n) :=
    (shifted_power hh h₀ hg hn).trans (he.pow (red_cubic hp hq) n)
  refine ⟨by simpa only [pow_one] using ht (n:=59) (m:=1) (k:=6) rfl,
    ht (k:=7) rfl,?_⟩
  have hd := (he.radial.mul (hh.pow 2)).congr ((Agree.refl (h^2)).mul hg.radial)
  have hc := (ht (n:=69) (m:=2) (k:=7) rfl).mul (red_cubic hp hq).radial
  rw [mul_comm (GD.radial _),mul_comm (GD.radial _)] at hc
  rw [show 5*(h^6*GD.radial h) = h^2*GD.radial (h^5) by
    rw [GD.radial,GD.radial,derivative_pow,Nat.cast_ofNat,map_ofNat]; ring]
  exact hd.trans hc

end DoublePlus

end J2.ThreeNinetyOne.Eleven
