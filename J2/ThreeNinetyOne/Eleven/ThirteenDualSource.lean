module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualCompare

/-! # Recover the pivot and residual equations from the original system -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

open Septic

def params (h : K[X]) (p q : K) : Point K :=
  let x := Jet.point h
  ⟨x.s,x.t,x.a,x.b-5*x.s*x.t-5*x.s^2,
    h.coeff 7-5-x.a-4*x.b-2*x.s*x.t-3*x.s^2,p,q⟩

theorem params_small [CharP (ResidueField O) 7]
    (hr : Match (Red O) 55 h.coeff (shape (ResidueField O))) (hp : Red O p 0) (hq : Red O q 0) :
    (params h p q).Small O := by
  obtain ⟨hs,ht,ha,hb,_⟩ := Jet.point_small hr
  have h₇ := hr 7 (by decide)
  rw [shape,show entry 7 = 5 from rfl,Int.cast_ofNat] at h₇
  refine ⟨hs,ht,ha,?_,?_,hp,hq⟩
  · simpa [params] using (hb.sub (((Red.ofNat O 5).mul hs).mul ht)).sub ((Red.ofNat O 5).mul (hs.pow 2))
  simpa [params] using (((((h₇.sub (Red.ofNat O 5)).sub ha).sub ((Red.ofNat O 4).mul hb)).sub
    (((Red.ofNat O 2).mul hs).mul ht))).sub ((Red.ofNat O 3).mul (hs.pow 2))

structure Source (O : ValuationSubring K) (h : K[X]) (v z : K) (ξ : Point K) : Prop where
  one : h.coeff 0 = 1
  first : h.coeff 1 = 5
  coors : ξ = params h ξ.j ξ.k
  small : ξ.Small O
  root : Match (Red O) 49 h.coeff (shape (ResidueField O))
  velocity : Red O v 1
  half : Red O z 0
  mean : meanSlot h.coeff 1 v z = 0
  pivot : ∀ i < 42, main h.coeff v z ξ.j ξ.k i = 0
  others : ∀ i < 10, rest h.coeff v z ξ.j ξ.k i = 0
  cross : Twin.cross h.coeff v z ξ.k = 0
  factor : Red O (z*ξ.k/7) 4
  coupling : ∃ d a A, Red O d 4 ∧ Red O a A ∧ z*ξ.j = d*h.coeff 6^7+7*a

variable [CharZero K]

theorem two_zero (y : Simultaneous h v z c e) (hc : c ≠ 0) (hi : i < 10) :
    resp₂ h.coeff v z c⁻¹ i = 0 := by
  have h₂ := y.two i hi
  rw [row2] at h₂
  unfold resp₂
  push_cast
  field_simp
  linear_combination -6*37*38*h₂

theorem three_zero (y : Simultaneous h v z c e) (he : e ≠ 0) (hi : i < 10) :
    resp₃ h.coeff v z e⁻¹ i = 0 := by
  have h₃ : row3 h.coeff 1 v z e i = 0 := by
    by_cases h' : i < 9
    · exact y.three i h'
    have hx : i = 9 := by omega
    subst i
    simpa [Septic.combine,conv,acc,y.one] using y.six 0 (by decide)
  rw [row3] at h₃
  unfold resp₃
  push_cast
  field_simp
  linear_combination -2*31*32*33*h₃

theorem source [CharP (ResidueField O) 7] [IsAlgClosed K]
    (y : Setup O f g h u v z c e U V Z) :
    Source O h (v/u) (z/u^2) (params h c⁻¹ e⁻¹) := by
  obtain ⟨hc,he⟩ := y.both_poles
  have hc' : c ≠ 0 := fun eq => hc (eq.symm ▸ O.zero_mem)
  have he' : e ≠ 0 := fun eq => he (eq.symm ▸ O.zero_mem)
  obtain ⟨hr,hz,_⟩ := y.resonance
  refine ⟨y.sys.one,y.first,rfl,params_small y.root (Red.reciprocal hc) (Red.reciprocal he),
    fun i hi => y.root i (by omega),?_,y.base.rz,y.sys.mean,?_,?_,hr,hz,y.coupling⟩
  · simpa using y.base.rw₀.add (Red.one O)
  · intro i hi
    unfold main
    split
    · rw [pow4_eq]
      exact y.sys.fourth _ (by omega) (by omega)
    split
    · rw [pow4_eq,conv_eq,← pow_succ]
      exact y.sys.fifth _ (by omega) (by omega)
    split
    · exact two_zero y.sys hc' (by split <;> omega)
    exact three_zero y.sys he' (by split <;> omega)
  intro i hi
  unfold rest
  split
  · exact two_zero y.sys hc' (by omega)
  exact three_zero y.sys he' (by split <;> omega)

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
