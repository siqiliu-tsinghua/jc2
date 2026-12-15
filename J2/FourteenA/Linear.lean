module

public import J2.Fourteen.Setup
public import J2.LogBlock.Divide

/-! # The linear factor at zero when the first parameter is nonzero -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem linear_scale (h : Block 1 P Q (5*b) U) (hb : red b ≠ 0)
    (hf : P.map red = X) (hg : Q.map red = X^14) :
    ∃ a d : O, P = X+C a ∧ red a = 0 ∧ red d ≠ 0 ∧ 5 = a^15*d := by
  have hp := h.first.natDegree_map red
  have hq := h.second.natDegree_map red
  rw [hf,natDegree_X,eq_comm] at hp
  rw [hg,natDegree_X_pow,eq_comm] at hq
  have hz : red (5*b) = 0 := by rw [map_mul,map_ofNat,five _,zero_mul]
  have hn : 5*b ≠ 0 := mul_ne_zero (by norm_num) (fun h₀ => hb (by rw [h₀,map_zero]))
  obtain ⟨z⟩ := h.zoom (by rw [hf,hp,pow_one]) (by rw [hg,hq]) hz hn
    (by rw [hp,hq]; decide)
  have hd := z.rigid (by intro he; contradiction) (fixed_rigid (.inl ⟨hp,hq⟩))
  have hs := z.block.off_zero hd
  let y := z.F.coeff 0
  have he : P.coeff 0 = z.ρ*y := by rw [z.first.coeff z.nz,hp,Nat.sub_zero,pow_one]
  have hu : IsUnit (b*y^15) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_mul,map_pow]; exact mul_ne_zero hb (pow_ne_zero _ hs))
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨P.coeff 0,z.d*v,h.first.eq_X_add_C hp,?_,?_,?_⟩
  · rw [he,map_mul,z.rz,zero_mul]
  · rw [map_mul]
    apply mul_ne_zero hd
    intro hz'
    have hh := congrArg red hv
    rw [map_mul,hz',mul_zero,map_one] at hh
    exact zero_ne_one hh
  have hh := z.source
  rw [hp,hq,show height 1 1 14 = 15 by rfl] at hh
  rw [he]
  linear_combination -5*hv+y^15*v*hh

structure Data (s : Setup O) (t : E) where
  a : O
  d : O
  P : O[X]
  V : O[X]
  ra : red a = 0
  rd : red d ≠ 0
  step : 5 = a^15*d
  monic : P.Monic
  degree : P.natDegree = 10
  reduction : P.map red = X^10+X^5+C t
  form : s.F = (X+C a)*P
  deriv : derivative P = C (5*s.u)*V
  inverse : P ∣ V*(X*((X+C a)*s.G))-1

theorem decompose (s : Setup O) (hf : s.f.map red = sparse 1 t) (ht : t ≠ 0) :
    Nonempty (Data s t) := by
  have hs := s.stem.map red
  rw [hf] at hs
  have hg := hs.first.1
  have hF : s.F.map red = X*(X^10+X^5+C t) := by
    rw [Setup.F,← reflect_map,hf,sparse,reflect_add,reflect_add,reflect_one,
      reflect_C_mul_X_pow,reflect_C_mul_X_pow,revAt_le (by decide),revAt_le (by decide),map_one]
    norm_num
    ring
  have hG : s.G.map red = X^14*1 := by rw [Setup.G,← reflect_map,hg,reflect_one,mul_one]
  have hd : (X^10+X^5+C t).natDegree = 10 := by
    have h₀ : (X^10+X^5+C t).natDegree ≤ 10 := by compute_degree!
    apply natDegree_eq_of_le_of_coeff_ne_zero h₀
    norm_num [coeff_X_pow,coeff_C]
  have hm : (X^10+X^5+C t).Monic := by
    rw [Monic,← coeff_natDegree,hd]
    norm_num [coeff_X_pow,coeff_C]
  have hc : IsCoprime (product 1 X (X^14)) ((X^10+X^5+C t)*1) := by
    have h := (coprime_linear (A := X^10+X^5+C t) (t := 0) (by simpa using ht)).symm
    rw [map_zero,sub_zero] at h
    rw [product,pow_one,mul_one]
    exact h.mul_left (h.mul_left h.pow_left)
  obtain ⟨A,B,P,Q,V,W,h₁,h₂,ha,hb,hp,hq,hl,hr,_,hw⟩ :=
    s.block.split monic_X (monic_X_pow _) hm monic_one hF hG hc
  have hq' := hr.second.natDegree_map red
  rw [hq,natDegree_one] at hq'
  have hq₀ := eq_one_of_monic_natDegree_zero hr.second hq'.symm
  subst Q
  rw [mul_one] at h₂
  subst B
  obtain ⟨a,d,rfl,ha',hd',he⟩ := linear_scale hl s.unit ha hb
  exact ⟨⟨a,d,P,W,ha',hd',he,hr.first,by rw [← hr.first.natDegree_map red,hp,hd],hp,h₁,
    hr.pure,by simpa only [product,pow_one,mul_one] using hw⟩⟩

end J2.FourteenA
