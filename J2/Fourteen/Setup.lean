module

public import J2.Fourteen.Partner
public import J2.Fourteen.Band
public import J2.LogBlock.Rigid

/-! # Normalizing the angle and the full four-row test at a place over five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good IsLocalRing LogBlock

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {J : K} {i j n : ℕ}

theorem Angle.source [CharZero K] (h : Angle f g J) :
    GD.theta 5 4 f g = 25*(C (-error f g)*X^25) := by
  obtain ⟨l,hl,_⟩ := balance (by decide : 0 < 5) (by decide : 0 < 4) (by decide : 0 < 25)
    h.first h.second h.nz h.law
  rw [← bracket_eq,(h.auxiliary hl).source,error,neg_neg]

theorem Angle.reflect_law [CharZero K] (h : Angle f g J) :
    density 1 (reflect 11 f) (reflect 14 g) = C (5*(5*error f g)) := by
  have hh := congrArg (reflect (11+14)) h.source
  rw [← map_ofNat C (n := 25),reflect_C_mul,reflect_C_mul,reflect_monomial,
    revAt_le (by decide),show 11+14-25 = 0 by decide,pow_zero,mul_one,
    GD.theta,reflect_sub,← map_natCast C,← map_natCast C,reflect_C_mul,reflect_C_mul,
    reflect_mul _ _ ((GD.radial_le _).trans h.fd) h.gd,reflect_mul _ _ h.fd
      ((GD.radial_le _).trans h.gd),GD.reflect_radial h.fd,GD.reflect_radial h.gd] at hh
  simp only [density,GD.radial,map_neg,map_mul,Nat.cast_one,pow_one,Nat.cast_ofNat,map_ofNat] at *
  linear_combination -hh

theorem mirror [Nontrivial R] {F : R[X]} (hf : F.coeff 0 = 1) (hd : F.natDegree ≤ n) :
    (reflect n F).Monic ∧ (reflect n F).natDegree = n := by
  have hu : (reflect n F).coeff n = 1 := by rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,hf]
  have he := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_reflect_le.trans (max_le le_rfl hd))
    (hu.trans_ne one_ne_zero)
  exact ⟨by rw [Monic,← coeff_natDegree,he,hu],he⟩

variable (O : ValuationSubring K)
local notation "red" => residue O

structure Setup where
  f : O[X]
  g : O[X]
  w : O[X]
  J : K
  angle : Angle (f.map O.subtype) (g.map O.subtype) J
  stem : Stem f g w
  mark : Mark (f.map red)
  trial : Trial (f.map O.subtype)

theorem Regular.setup [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]
    {P Q : Plane K} (h : Regular P Q f J) : Nonempty (Setup O) := by
  obtain ⟨F,G,W,Z,v,c,d,κ,ha,hp⟩ := h.packet
  obtain ⟨a,b,p,q,w,h₁,h₂,hf,hg,hs,hm⟩ := ha.base O
  have ht : Trial F := fun _ hj => hp.test ha hj
  have hh := (ha.change h₁).change h₂
  rw [← hf,← hg] at hh
  exact ⟨⟨p,q,w,_,hh,hs,hm,by rw [hf]; exact (ht.change h₁).change h₂⟩⟩

namespace Setup
variable {O} (s : Setup O)

def F := reflect 11 s.f
def G := reflect 14 s.g
def u := error s.f s.g

theorem Fdegree : s.F.natDegree = 11 := (mirror s.stem.origins.1 s.stem.degree₁).2
theorem Gdegree : s.G.natDegree = 14 := (mirror s.stem.origins.2 s.stem.degree₂).2

theorem test : Test (s.w.map O.subtype) := s.trial _ (s.stem.map _).jet

theorem block [CharZero K] : Block 1 s.F s.G (5*s.u) 1 := by
  refine ⟨by decide,(mirror s.stem.origins.1 s.stem.degree₁).1,
    (mirror s.stem.origins.2 s.stem.degree₂).1,isCoprime_one_right,?_⟩
  apply Polynomial.map_injective O.subtype O.subtype_injective
  have hh := s.angle.reflect_law
  rw [reflect_map,reflect_map,error_map] at hh
  simp only [F,G,u,density,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_C,map_X,Polynomial.map_ofNat,Polynomial.map_one,← derivative_map,map_mul,map_ofNat,
    Nat.cast_one,mul_one] at hh ⊢
  exact hh

variable [CharP (ResidueField O) 5]

theorem unit : red s.u ≠ 0 := by
  rw [u,← error_map]
  exact s.mark.unit (s.stem.map red)

theorem low : red (5*s.u) = 0 := by rw [map_mul,map_ofNat,five _,zero_mul]

theorem ne [CharZero K] : 5*s.u ≠ 0 := by
  exact mul_ne_zero (by norm_num) (fun he => s.unit (by rw [he,map_zero]))

end Setup

end J2.Fourteen
