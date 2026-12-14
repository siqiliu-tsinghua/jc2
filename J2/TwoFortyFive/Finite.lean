module

public import J2.TwoFortyFive.Witness
public import J2.GD.Triples.Finite

/-! # All normalized roots and all eight label assignments modulo 97 -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive.Triple

namespace Finite
local instance : Fact (Nat.Prime 97) := ⟨by decide⟩
abbrev F := ZMod 97

def marks : List F := [46,54]

def clean (ns : List F) : Bool :=
  ns.all fun x => ns.all fun y => ns.all fun z =>
    x+y+z+7 != 0 || marks.all fun a => marks.all fun b => marks.all fun c =>
      obstruction x y z a b c != 0

def valid (r i j k : F) : Prop :=
  i+j+k = -7 ∧ i*j+j*k+k*i = r ∧ i*j*k = 21-2*r ∧ clean [i,j,k] = true

set_option maxRecDepth 8192 in
theorem first : valid 14 23 28 39 := by unfold valid; decide +kernel

set_option maxRecDepth 8192 in
theorem second : valid 21 48 58 81 := by unfold valid; decide +kernel

variable {K : Type*} [Field K] {r i j k : F} {x y z a b c : K}

theorem roots (φ : F →+* K) (hv : valid r i j k) (h : node (φ r) x = 0) :
    ∃ t ∈ [i,j,k], x = φ t := by
  have h₁ := congrArg φ hv.1
  have h₂ := congrArg φ hv.2.1
  have h₃ := congrArg φ hv.2.2.1
  simp only [map_mul,map_add,map_sub,map_neg,map_ofNat] at h₁ h₂ h₃
  have he : (x-φ i)*(x-φ j)*(x-φ k) = 0 := by
    unfold node at h
    linear_combination h-x^2*h₁+x*h₂-h₃
  simp only [mul_eq_zero,sub_eq_zero] at he
  rcases he with (hh|hh)|hh
  · exact ⟨i,by simp,hh⟩
  · exact ⟨j,by simp,hh⟩
  · exact ⟨k,by simp,hh⟩

theorem mark (φ : F →+* K) (h : label a = 0) :
    ∃ t ∈ marks, a = φ t := by
  have h₁ := congrArg φ (show (46:F)+54 = 3 by decide +kernel)
  have h₂ := congrArg φ (show (46:F)*54 = 1029 by decide +kernel)
  rw [map_add,map_ofNat φ 3] at h₁
  rw [map_mul,map_ofNat φ 1029] at h₂
  have he : (a-φ 46)*(a-φ 54) = 0 := by
    unfold label at h
    linear_combination h-a*h₁+h₂
  rcases mul_eq_zero.mp he with hh|hh
  · exact ⟨46,by simp [marks],sub_eq_zero.mp hh⟩
  exact ⟨54,by simp [marks],sub_eq_zero.mp hh⟩

theorem no (φ : F →+* K) (hv : valid r i j k)
    (h : Witness (φ r) x y z a b c) : False := by
  obtain ⟨x',hx,rfl⟩ := roots φ hv h.root₁
  obtain ⟨y',hy,rfl⟩ := roots φ hv h.root₂
  obtain ⟨z',hz,rfl⟩ := roots φ hv h.root₃
  obtain ⟨a',ha,rfl⟩ := mark φ h.mark₁
  obtain ⟨b',hb,rfl⟩ := mark φ h.mark₂
  obtain ⟨c',hc,rfl⟩ := mark φ h.mark₃
  have hw := Witness.transport φ (RingHom.id F) φ.injective _ _ _ _ _ _ _ h
  have ht := hv.2.2.2
  unfold clean at ht
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht x' hx) y' hy) z' hz
  rw [Bool.or_eq_true,bne_iff_ne] at hh
  have hs := hh.resolve_left (not_not.mpr hw.sum)
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs a' ha) b' hb) c' hc
  exact (bne_iff_ne.mp he) hw.vanish

end Finite

theorem Witness.impossible {K : Type*} [Field K] [CharZero K] {r x y z a b c : K}
    (h : Witness r x y z a b c) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 97)
  obtain ⟨r,x,y,z,a,b,c,w⟩ := h.special A
  let φ := ZMod.castHom (dvd_refl 97) (IsLocalRing.ResidueField A)
  rcases w.shape with he|he
  · rw [he,← map_ofNat φ 14] at w
    exact Finite.no φ Finite.first w
  rw [he,← map_ofNat φ 21] at w
  exact Finite.no φ Finite.second w

end J2.TwoFortyFive.Triple
