module

public import J2.ThreeEightyNine.FiveQuadratic
public import J2.ThreeEightyNine.EightDerivative
public import J2.Eightfold.Products
public import J2.Eightfold.InverseSums

/-! # Recovering the three pole constraints from the octuple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K} {D : K[X]}

open scoped Classical
open Eightfold

namespace Three

omit [CharZero K] [IsAlgClosed K] in
private theorem scalar {a b L t v w m k v' w' : K} (hl : L ≠ 0) (hv : v ≠ 0)
    (h₁ : 5*a*L*v' = -(2*b*L+3*a*t)*v)
    (h₂ : 2*a*L*w' = -(b*L+2*a*t)*w)
    (he : m*w = k*v^2) :
    6*a*(m*w'-2*v*v') + (2-10*(k-1))*a*v*v' = (1+(k-1))*b*v^2 := by
  have hh : 6*a*v*w' = (b*v+10*a*v')*w := by
    apply mul_left_cancel₀ hl
    linear_combination 3*v*h₂ - 2*w*h₁
  apply mul_left_cancel₀ hv
  linear_combination m*hh + (b*v+10*a*v')*he

theorem point_data (g : Three P Q R T f J 5 2) (h : Mother f F L W r)
    (hz : z ∈ group f 8) :
    let m := entry (T 2) 3 65
    let V := numer T F 1
    let B := C m*numer T F 2 - V^2
    ∃ l, Point F V B (13*m^7/(48*J)) z l := by
  obtain ⟨hv,_,k,hk,he,ha⟩ := g.polar h hz
  obtain ⟨h₁,h₂⟩ := g.derivatives h hz
  obtain ⟨_,_,_,_,hl,_⟩ := h.cut hz
  have hn := g.jn
  dsimp only
  refine ⟨k-1,by linear_combination hk,hv,?_,?_,?_⟩
  · field_simp
    linear_combination ha
  · rw [eval_sub,eval_mul,eval_C,eval_pow,he]
    ring
  · simp only [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,
      eval_sub,eval_mul,eval_C,show 2-1 = 1 by decide,pow_one]
    exact scalar hl hv h₁ h₂ he

end Three

theorem Five.pencil (g : Five P Q R T f J A) (h : Mother f F L W r) :
    ∃ V B D : K[X], ∃ u v w h l m : K, Pencil F V B D u v w h l m := by
  let t := entry (T 2) 3 65
  let V := numer T F 1
  let B := C t*numer T F 2-V^2
  let q := 13*t^7/(48*J)
  have ht : t ≠ 0 := g.toThree.seed
  have hn := g.jn
  have hh : q ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
    (mul_ne_zero (by norm_num) hn)
  have hs : ∀ z ∈ group f 8, ∃ l, Point F V B q z l := fun _ hz => g.toThree.point_data h hz
  choose! l hl using hs
  obtain ⟨u,v,w,hu,hv,hw,he,he'⟩ := repeated g.sites (fun z => 1-3*l z) (by
    intro z hz
    linear_combination 9*(hl z hz).label)
  have hf : F = (X-C u)*((X-C v)*(X-C w)) := by
    rw [h.roots,he]
    simp [ClockReduction.sites,hu,hv,hw]
  have hl' : l u = l v := by linear_combination -he'/3
  obtain ⟨hb,D,z,_,hd,hR⟩ := g.relations h
  obtain ⟨_,_,hd'⟩ := g.toThree.degrees h.cubic h.three
  refine ⟨V,B,D,u,v,w,q,l u,l w,⟨hu,hv,hw,hf,h.cubic,h.three⟩,(hd' 1).1,hb,
    ⟨hd,_,C (A*t)*(X-C z),hR,rfl⟩,hh,hl u (by simp [he]),?_,hl w (by simp [he])⟩
  rw [hl']
  exact hl v (by simp [he])

end J2.ThreeEightyNine.Eights
