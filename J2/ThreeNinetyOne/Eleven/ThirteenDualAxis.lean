module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualReduce

/-! # The ratio of the two inverse multipliers on the remaining axis -/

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

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

structure Axis (O : ValuationSubring K) (h : K[X]) (v z : K) (ξ : Point K) (δ : K)
    (T : ResidueField O) (F : Polynomial (ResidueField O)) : Prop where
  stage : Stage O h v z ξ δ 0 T 0 0 F
  active : T ≠ 0
  left : Red O (δ^2*ξ.j) 0
  right : Red O (δ^2*ξ.k) 0
  ratio : Red O (ξ.k/ξ.j) 0
  joint : Red O (δ^14*(z*ξ.j)) (4*T^7)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Stage.axis (st : Stage O h v z ξ δ S T A B F)
    (hi : Red O (δ^2*ξ.j) I) (hj : Red O (δ^2*ξ.k) J) : Axis O h v z ξ δ T F := by
  obtain ⟨hs,ha,hb,ht,he⟩ := st.reduced hi hj
  subst S A B J
  have h₆ := st.six.pow 7
  simp only [mul_zero,add_zero,mul_pow,← pow_mul] at h₆
  have hL : Red O (δ^14*(z*ξ.j)) (4*T^7) := by
    obtain ⟨x,y,Y,hx,hy,hen⟩ := st.src.coupling
    rw [hen]
    convert (hx.mul h₆).add (st.seven.mul hy) using 1
    · norm_num
      ring
    ring
  have hR : Red O (δ^14*(z*ξ.k)) 0 := by
    convert st.seven.mul st.src.factor using 1 <;> ring
  have hn : (4:ResidueField O)*T^7 ≠ 0 := mul_ne_zero (char_ne 4 (by decide)) (pow_ne_zero _ ht)
  have hn' := hL.ne hn
  have hi' : ξ.j ≠ 0 := by intro h; simp [h] at hn'
  have hr : Red O (ξ.k/ξ.j) 0 := hR.solve hL hn (by field_simp) (by ring)
  have hj' : Red O (δ^2*ξ.k) 0 := by
    convert hi.mul hr using 1
    · field_simp
    ring
  have hI := (mul_eq_zero.mp (hj.unique hj')).resolve_left (char_ne 4 (by decide))
  subst I
  exact ⟨st,ht,hi,hj',hr,hL⟩

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
