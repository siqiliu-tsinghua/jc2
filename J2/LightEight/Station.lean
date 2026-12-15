module

public import J2.LightEight.Motion

/-! # Keep the endpoint scale and the logarithmic derivative together -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)

structure Station (M F G H : K[X]) (α J ε z d p ν x y : K) : Prop where
  point : Endpoint F G H α J ε z d p ν x y
  motion : Motion F G H M z ε
  scale : α = M.eval z*d^4*p

theorem station [CharZero K] [IsAlgClosed K] (h : Twin P Q R f J) (hm : Sextic f M)
    (e : EndPoint z ε) (t : Clearing P Q W) (o : Rows W α F G H) :
    ∃ d p ν x y, Station M F G H α J ε z d p ν x y := by
  have site := t.site h hm e
  have motion := observe h hm e t o site
  obtain ⟨u,w,a,b,hv,_⟩ := motion.flow
  obtain ⟨d,σ,g⟩ := site.normalize
  obtain ⟨hc,hf,hg,hh⟩ := o.scaled e g
  let p := value σ 257
  have hp : p ≠ 0 := fun hz => o.nz (by rw [hc,show value σ 257 = 0 from hz,mul_zero])
  let r := value σ 269/p
  let s := value σ 271/p
  have hr : value σ 257*r = value σ 269 := mul_div_cancel₀ _ hp
  have hs : value σ 257*s = value σ 271 := mul_div_cancel₀ _ hp
  refine ⟨d,p,_,r,s,⟨⟨σ,g.frame,g.same,rfl,rfl,hr,hs⟩,g.dn,hp,?_,?_,?_,?_,⟨u,w,a,b,hv⟩⟩,motion,hc⟩
  · rw [hc,← g.constant]
    unfold p
    rcases e with ⟨_,rfl⟩|⟨_,rfl⟩ <;> ring
  · apply mul_left_cancel₀ o.nz
    rw [hf,hc]; ring
  · apply mul_left_cancel₀ o.nz
    rw [hg,hc,← hr]; ring
  · apply mul_left_cancel₀ o.nz
    rw [hh,hc,← hs]; ring

theorem station_equal
    (u : Station M F G H α J (-1) 0 (β*(w-1)) p ν x y)
    (v : Station M F G H α J 1 1 (β*w) p ν x y)
    (hw : gap w = 0) : M.eval 0 = M.eval 1 := by
  have he : β*(w-1) = -(β*w) := by unfold gap at hw; linear_combination β*hw
  have hh := u.scale.symm.trans v.scale
  rw [he,show (-(β*w))^4 = (β*w)^4 by ring] at hh
  exact mul_right_cancel₀ (pow_ne_zero _ v.point.unit) (mul_right_cancel₀ v.point.pn hh)

end J2.LightEight
