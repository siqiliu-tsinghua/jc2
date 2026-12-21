module

public import J2.ThreeNinetyOne.Eleven.VisibleConflict

/-! # Excluding the negative jump of ninety-eight -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


variable [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]

theorem high (hf : RedPoly O f (L 1^2)) (hh : RedPoly O h H)
    (h₀ : h.coeff 0 = 1) (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hf' : Agree 49 (h^4) f) (hg' : Agree 49 (h^5) g)
    (hi : 39 ≤ i) (hi' : i ≤ 41) :
    Red O ((7:K)⁻¹*(h^6*GD.radial h).coeff i) (amplitude i) := by
  have hf₀ : f.coeff 0 = 1 := by
    rw [← hf'.coeff (by decide : 0 < 49),unit_origin_pow h₀]
  obtain ⟨b,p,hb,hp,hq⟩ := center hf hf₀
  obtain ⟨y,R,hy,hr⟩ := lifted hf hh h₀ df dg hf' hg' hb hp hq
  obtain ⟨w,W,hw,he⟩ := root_approx hf hh h₀ hf' hb hp hr
  rw [((he.pow 6).mul he.radial).coeff (by omega)]
  apply compare_seventh hb hp hy hw _ hi hi'
  have hd : (L b*g).natDegree ≤ 28 := by
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (by unfold linear; compute_degree : (L b).natDegree ≤ 1) dg
  rw [((Agree.refl (L b)).mul ((he.symm.pow 5).trans hg')).coeff (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem no_square {s : K[X]} {u v z : K} {U V Z : ResidueField O}
    (hf : RedPoly O f (L 1^2)) (hh : RedPoly O h H)
    (h₀ : h.coeff 0 = 1) (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hf' : Agree 49 (h^4) f) (hg' : Agree 49 (h^5) g)
    (hu : Red O u U) (hv : Red O v V) (hz : Red O z Z)
    (ha : U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0) (hm : MeanAt H U V Z)
    (hr : Response 7 37 38 h r s (secondDrive h u v z) j) (hj : j ≠ 0) : False := by
  obtain ⟨q,w,d,hd⟩ := hr.visible hj h₀
  obtain ⟨ν,a,hn,he⟩ := visible_row hh (red_second hh hu hv hz) h₀ hd
    (fun i hi => high hf hh h₀ df dg hf' hg' (by omega) (by omega))
  apply incompatible _ hm ha ν a hn he
  have hc := (hh.coeff 0).eq (Red.one O) h₀
  have hx : X ∣ H-1 := X_dvd_iff.mpr (by rw [coeff_sub,hc,coeff_one_zero,sub_self])
  have ht : Agree 6 (H^7) 1 := by
    rw [Agree,← one_pow 7 (M:=Polynomial (ResidueField O)),← sub_pow_char _ _ (p:=7)]
    exact (pow_dvd_pow X (by decide : 6 ≤ 7)).trans (pow_dvd_pow_of_dvd hx _)
  have hs := (((hh.pow 4).agree hf hf').lower (by decide : 6 ≤ 49)).pow 2
  rw [← pow_mul,← pow_mul,show 4*2=7+1 from rfl,pow_succ] at hs
  apply Agree.trans _ hs
  simpa only [one_mul] using ht.symm.mul (Agree.refl H)

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
