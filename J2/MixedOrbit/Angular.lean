module

public import J2.OuterFour.Contacts

/-! # The third diagonal has the same angular parameter as the second -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour GD

open Variation

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}

variable {p e l : K}

/-- This normalization avoids introducing a further root or a sign when the
third coefficient is read in the two charts. -/
def beta (w : K) := 23+42*w+30*w^2

theorem ratio_three [CharZero K] (g : FivePairs.AngleData p e d t) :
    11*(p^3+p*e+e) = p^3*beta (ratio p e) := by
  have he : 2*(2-p)*e = 9*(p-1) := by
    apply mul_left_cancel₀ g.en
    linear_combination (p+1)*g.sixth-6*g.seventh
  have hf := g.project.1
  unfold FivePairs.base at hf
  have hp : p ≠ 0 := by intro hz; norm_num [hz] at hf
  have hn : 2-p ≠ 0 := by intro hz; rw [← sub_eq_zero.mp hz] at hf; norm_num at hf
  let s := 2*(2-p)
  have hs : s ≠ 0 := mul_ne_zero (by norm_num) hn
  have hh : s*p^2*ratio p e = 3*(p-1) := by
    linear_combination s/3*ratio_mul g + he/3
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) hp)
  calc
    _ = 11*s^2*p^4+11*s*p*(p+1)*(9*(p-1)) := by
      change s*e = _ at he
      rw [← he]; ring
    _ = 23*s^2*p^4+42*s*p^2*(3*(p-1))+30*(3*(p-1))^2 := by
      unfold s
      linear_combination -6*(p+1)^2*hf
    _ = _ := by rw [← hh]; unfold beta; ring

def last (z : K) (f u v h : K[X]) (i : ℕ) := OuterFour.read z f u v h 3 i

structure Final (Z S T : ℕ → K) (r a b c d k w : K) : Prop where
  zero : 11*T 0 = Z 0*k^3*beta w
  one : T 1 = r*27*T 0
  two : 2*T 2 = r*42*T 1+a*18*T 0+b*6*S 0
  three : 3*T 3 = r*57*T 2+a*33*T 1+b*7*S 1+c*9*T 0+d*60*S 0

structure Local (z : K) (f u v h : K[X]) (r a b c d k w : K) : Prop where
  head : Contacts z f u v r a b c d k w
  low : ∀ i < 3, (atRoot z (OuterFour.row f u v h 3)).coeff i = 0
  tail : Final (top z f) (quad z f u v) (last z f u v h) r a b c d k w

theorem complete [CharZero K] (g : Test f u v h z J k) :
    ∃ r a b c d w, Local z f u v h r a b c d k w := by
  obtain ⟨p,e,d',t,l,hi,hl⟩ := g.angle.first
  obtain ⟨r,a,b,c,d,hc⟩ := g.angle.rows
  let V := OuterFour.read z f u v h
  have ht (i : ℕ) : top z f i = V 0 i := rfl
  have hv (i : ℕ) : quad z f u v i = V 2 i := rfl
  refine ⟨r,a,b,c,d,ratio p e,g.of_initial hi hl hc,g.low 3 (by decide),?_,?_,?_,?_⟩
  all_goals simp only [ht,hv,V,last]
  · rw [hi.three,hi.zero,← hl]
    linear_combination (Variation.leading z (expand K 2 f))^3*l^3*ratio_three hi.data
  · have := hc.one 3 (by decide); norm_num [baseDegree] at this; exact this
  · have := hc.two 3 (by decide); norm_num [baseDegree,above] at this; exact this
  have := hc.three 3 (by decide); norm_num [baseDegree,above] at this; exact this

end J2.MixedOrbit
