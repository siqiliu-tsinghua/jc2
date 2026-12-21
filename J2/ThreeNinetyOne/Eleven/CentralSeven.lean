module

public import J2.ThreeNinetyOne.Eleven.CubicTaylor
public import J2.ThreeNinetyOne.Eleven.CentralUnique

/-! # One extra factor of seven in the divided derivative -/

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


variable [CharP (ResidueField O) 7] [CharZero K]

theorem lifted_seven (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0)
    (hn : 7 ∣ n) (h₂ : 7 ∣ n.choose 2) (h₃ : 7 ∣ n.choose 3) :
    RedPoly O (C (343:K)⁻¹*(g^n-prediction n b c)) 0 := by
  obtain ⟨r,hr',hg⟩ := divided_difference hr
  let M := delta b c+7*r
  let A := L (1:K)^3
  have hm : RedPoly O M (firstPoly (ResidueField O)) := by
    simpa only [zero_mul,mul_zero,add_zero] using
      (delta_red hb hc).add ((RedPoly.ofNat O 7).mul hr')
  have h₇ : (7:Polynomial (ResidueField O)) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  have hu := (RedPoly.ofNat O 7).mul hm
  rw [h₇,zero_mul] at hu
  have ha := (red_line (Red.one O)).pow 3
  obtain ⟨w,hw,he⟩ := taylor_three ha hu n
  rw [(CharP.cast_eq_zero_iff (Polynomial (ResidueField O)) 7 _).mpr h₃,zero_mul] at hw
  obtain ⟨m,hm'⟩ := hn
  obtain ⟨k,hk⟩ := h₂
  have hz := (((RedPoly.nat O m).mul (ha.pow (n-1))).mul hr').add
    ((((RedPoly.nat O k).mul (ha.pow (n-2))).mul ((hm.pow 2).sub ((first_red O).pow 2))).add
      ((hm.pow 3).mul hw))
  simp only [sub_self,mul_zero,add_zero] at hz
  apply unscale hz
  have hv : g = A+7*M := by rw [hg]; unfold A M reference; ring
  rw [hv,show A = L 1^3 from rfl,he]
  have hm'' := congrArg (Nat.cast : ℕ → K[X]) hm'
  have hk' := congrArg (Nat.cast : ℕ → K[X]) hk
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm'' hk'
  simp only [prediction,hm'',hk',M,delta]
  ring

theorem divided_read (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0) :
    RedPoly O (C (343:K)⁻¹*(g^13447-prediction 13447 b c)) 0 := by
  apply lifted_seven hb hc hr (by decide)
  · rw [← binom_eq]
    decide +kernel
  rw [← binom_eq]
  decide +kernel

omit [CharP (ResidueField O) 7] [CharZero K] in
theorem root_gaps (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) :
    (∃ r R, RedPoly O r R ∧ Agree 49 (g^1921) (h+343*r)) ∧
    (∃ s S, RedPoly O s S ∧ Agree 49 (g^13447) (h^7+2401*s)) := by
  obtain ⟨w,W,hw,he⟩ := lift_cube (hh.pow 4) (unit_origin_pow h₀ 4)
  obtain ⟨v,V,hv,ha⟩ := improve hw (Red.ofNat O 49)
  norm_num at ha
  simp only [map_ofNat] at ha
  constructor
  · refine ⟨_,_,hh.mul hw,?_⟩
    apply (hg.symm.pow 1921).trans
    rw [show (h^5)^1921 = h*(h^4)^2401 by ring,show h+343*(h*w) = h*(1+343*w) by ring]
    exact (Agree.refl h).mul he
  refine ⟨_,_,(hh.pow 7).mul hv,?_⟩
  apply (hg.symm.pow 13447).trans
  rw [show (h^5)^13447 = h^7*((h^4)^2401)^7 by ring,
    show h^7+2401*(h^7*v) = h^7*(1+2401*v) by ring,← ha]
  exact (Agree.refl _).mul (he.pow 7)

theorem low_read (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) (hg' : RedPoly O g (L 1^3))
    (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0) (hi : i < 49) :
    Red O ((49:K)⁻¹*(h.coeff i-((value 1921 i:K)+
      7*((leftCoeff 1921 i:K)*b+(rightCoeff 1921 i:K)*c)))) 0 := by
  obtain ⟨r,R,hr',he⟩ := (root_gaps hh h₀ hg).1
  have hv := (read_power hg' hb hc hr 1921).coeff i
  rw [coeff_C_mul,coeff_sub,coeff_zero,prediction_coeff,he.coeff hi,coeff_add,
    ← map_ofNat C 343,coeff_C_mul] at hv
  rw [show h.coeff i+343*r.coeff i-((value 1921 i:K)+
      7*((leftCoeff 1921 i:K)*b+(rightCoeff 1921 i:K)*c)) =
      h.coeff i-((value 1921 i:K)+7*((leftCoeff 1921 i:K)*b+(rightCoeff 1921 i:K)*c))+
        343*r.coeff i by ring,mul_add,show (49:K)⁻¹*(343*r.coeff i) = 7*r.coeff i by
          field_simp; ring] at hv
  have hz := (red_mod O 7).mul (hr'.coeff i)
  norm_num at hz
  simpa only [sub_zero,add_sub_cancel_right] using hv.sub hz

theorem high_read (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0) (hi : i < 49)
    (hl : 49 ∣ leftCoeff 13447 i) (hu : 49 ∣ rightCoeff 13447 i) :
    Red O ((343:K)⁻¹*((h^7).coeff i-(value 13447 i:K))) 0 := by
  obtain ⟨s,S,hs,he⟩ := (root_gaps hh h₀ hg).2
  have hv := (divided_read hb hc hr).coeff i
  rw [coeff_C_mul,coeff_sub,coeff_zero,prediction_coeff,he.coeff hi,coeff_add,
    ← map_ofNat C 2401,coeff_C_mul] at hv
  obtain ⟨k,hk⟩ := hl
  obtain ⟨j,hj⟩ := hu
  rw [hk,hj,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hv
  have hz := ((red_mod O 7).mul (hs.coeff i)).sub
    (((Red.nat O k).mul hb).add ((Red.nat O j).mul hc))
  norm_num at hz
  have hx := hv.sub hz
  rw [sub_zero] at hx
  convert hx using 1
  field_simp
  ring

end DoublePlus

end J2.ThreeNinetyOne.Eleven
