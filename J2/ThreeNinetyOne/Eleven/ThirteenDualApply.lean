module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualSource

/-! # The computed residuals for an actual simultaneous root -/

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

/-- In the chosen coordinates, the specified low coefficients agree up
to small integral multiples of seven. -/
def offset (i : ℕ) : ℕ := if i = 4 ∨ i = 7 then 3 else if i = 5 then 2 else 0

set_option maxHeartbeats 1200000 in
theorem anchor [CharZero K] (h₀ : h.coeff 0 = 1) (h₁ : h.coeff 1 = 5)
    (hx : ξ = params h ξ.j ξ.k) (hi : i ≤ 5 ∨ i = 7) :
    h.coeff i-ref ξ i = 7*offset i*(ξ.s*ξ.t+ξ.s^2) := by
  rw [hx]
  rcases hi with hi|rfl
  · interval_cases i <;>
      norm_num [offset,ref,root,Seven.coeffs,Point.value,params,Jet.point,Jet.coords,h₀,h₁] <;> ring
  norm_num [offset,ref,root,Seven.coeffs,Point.value,params,Jet.point,Jet.coords]
  ring

structure Precision (O : ValuationSubring K) (h : K[X]) (ξ : Point K) (d : K)
    : Prop extends Bound O ξ d where
  sixth : Red O (d*h.coeff 6^7) 0

namespace Source
variable (y : Source O h v z ξ) (pr : Precision O h ξ d)

include y pr
variable [CharZero K]

theorem annihilate (hp : p = ξ.j ∨ p = ξ.k) : Red O (d*p*z) 0 := by
  rcases hp with rfl|rfl
  · obtain ⟨k,a,A,hk,ha,he⟩ := y.coupling
    rw [mul_assoc,mul_comm ξ.j,he]
    convert (hk.mul pr.sixth).add (pr.seven.mul ha) using 1 <;> ring
  convert pr.seven.mul y.factor using 1
  · ring
  ring

theorem compare : Compare O d h.coeff (ref ξ) v (approx ξ) z ξ.j ξ.k := by
  obtain ⟨hs,ht,_,_,_,hi,hj⟩ := y.small
  refine ⟨y.root,residue y.small,?_,y.velocity,speed_one y.small,y.half,hi,hj,
    fun _ => y.annihilate pr,?_,?_⟩
  · intro i h
    rw [anchor y.one y.first y.coors h]
    convert (pr.seven.mul (Red.nat O (offset i))).mul ((hs.mul ht).add (hs.pow 2)) using 1 <;> ring
  · intro p hp
    rw [y.mean,zero_sub,mul_neg]
    simpa only [neg_zero] using (mean_zero pr.toBound hp).neg
  intro i hi
  rw [y.pivot i hi,zero_sub,mul_neg]
  simpa only [neg_zero] using (pivot_zero pr.toBound hi).neg

variable [CharP (ResidueField O) 7] [IsAlgClosed K]

theorem gap (hi : i < 49) :
    Red O (d*(h.coeff i-ref ξ i)) 0 :=
  ((y.compare pr).same i hi).red

theorem response (hi : i < 10) :
    Red O (d*out ξ (42+i)) 0 := by
  have ht := (y.compare pr).remainder hi
  rw [y.others i hi] at ht
  have he := record pr.toBound (show 42+i < 60 by omega)
  simp only [tests,ite_eq_right (show ¬42+i < 42 by omega),ite_eq_left (show 42+i < 52 by omega),
    Nat.add_sub_cancel_left,Nat.cast_zero] at he
  convert (ht.add he).neg using 1 <;> ring

theorem resonance :
    Red O (d*(out ξ 58+(v-1)*out ξ 59)) 0 := by
  have ht := (y.compare pr).cross
  rw [y.cross] at ht
  have ha := record pr.toBound (by decide : 58 < 60)
  have hb := record pr.toBound (by decide : 59 < 60)
  simp only [tests,show ¬58 < 42 by decide,show ¬59 < 42 by decide,
    show ¬58 < 52 by decide,show ¬59 < 52 by decide,
    show ¬58 < 56 by decide,show ¬59 < 56 by decide,
    show ¬58 < 58 by decide,show ¬59 < 58 by decide,show 59 ≠ 58 by decide,
    ↓reduceIte,Nat.cast_zero,Nat.cast_one] at ha hb
  convert ((ht.add ha).add ((y.velocity.sub (Red.one O)).mul hb)).neg using 1 <;> ring

theorem shift (hi : i < 4) :
    Red O (d*(translate h.coeff (9+i)-out ξ (52+i))) 0 := by
  have ht := (translated (close_rules O d) (y.compare pr).same (9+i)).red
  have he := record pr.toBound (show 52+i < 60 by omega)
  simp only [tests,ite_eq_right (show ¬52+i < 42 by omega),ite_eq_right (show ¬52+i < 52 by omega),
    ite_eq_left (show 52+i < 56 by omega),Nat.add_sub_cancel_left] at he
  convert ht.add he using 1 <;> ring

end Source

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
