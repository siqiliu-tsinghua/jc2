module

public import J2.Seven360.Fourth.Clock.Numbers

/-! # Incompatibility in residue characteristic 5189 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


variable {ρ a b : K} {x y : Sample K} {d : Data} {M G : K[X]}

structure Slopes (x y : Sample K) (ρ a b t : K) : Prop where
  angle : x.ν = -ρ^5*t^17*y.ν
  area : x.D = ρ^2*t^12*y.D
  left : x.H*x.k*a = x.B*x.k - 13*x.F*y.k*ρ*t^5
  right : y.H*y.k*b*t^5 = -y.B*y.k*ρ*t^5+13*y.F*x.k

theorem Slopes.forces (h : Slopes x y ρ a b t) (hx : x.ok) (hy : y.ok) (ht : Test x y d) :
    t^26 = d.w ∧ ρ = (d.r:K)*t^7 ∧
    ρ-1-a = d.l+(d.r:K)*t^7+(d.a:K)*t^12 ∧ 1-ρ+b = 1+(d.b:K)*t^7+(d.c:K)*t^21 := by
  obtain ⟨hk,hn,_,hh⟩ := hx
  obtain ⟨hl,hm,hD,hG⟩ := hy
  obtain ⟨hr,hw,hi,hj,hu,hv⟩ := ht
  have hρ : ρ ≠ 0 := by intro he;apply hn;rw [h.angle,he];simp
  have hs : t ≠ 0 := by intro he;apply hn;rw [h.angle,he];simp
  rw [h.angle,h.area] at hr hw
  have hr' : ρ = (d.r:K)*t^7 := by
    apply mul_right_cancel₀ (show ρ^4*t^17*y.ν*y.D^2 ≠ 0 by simp [hρ,hs,hm,hD])
    linear_combination -hr
  have hw' : t^26 = d.w := by
    apply mul_right_cancel₀ (show ρ^10*t^34*y.ν^2*y.D^5 ≠ 0 by simp [hρ,hs,hm,hD])
    linear_combination -hw
  refine ⟨hw',hr',?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hh hk)
    rw [hr']
    have he := h.left
    rw [hr'] at he
    linear_combination -he - x.k*hi - t^12*hj
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hG hl) (pow_ne_zero 5 hs))
  rw [hr']
  have he := h.right
  rw [hr'] at he
  linear_combination he - y.k*t^12*hu - hv - y.H*y.k*d.c*hw'

structure Problem (M G : K[X]) (x y : Sample K) (t : K) : Prop where
  deg : M.natDegree = 6
  aux : G.natDegree = 7
  first : M.eval 0 = 1
  unit : M.eval 1 ≠ 0
  slopes : Slopes x y (M.eval 1) ((derivative M).eval 0) ((derivative M).eval 1) t
  eqn : operator 17 M G = -17

theorem obstruct [CharP K 5189] (i j : Fin 5)
    (h : Problem M G (fromMark K i) (fromMark K j) t) : False := by
  obtain ⟨ht,hr,ha,hb⟩ := h.slopes.forces (marks_ok i) (marks_ok j) (tests_ok i j)
  obtain ⟨m,hm,h₃⟩ := mother h.deg
  obtain ⟨g,hg⟩ := auxiliary h.aux
  have hc := h.eqn
  rw [hm,hg] at hc
  apply obstructions i j m g t _ hc
  have h₀ := h.first
  have h₁ := h.unit
  obtain ⟨e,f,u,v⟩ := first_two m
  rw [hm,e] at h₀
  rw [hm,f] at h₁ hr
  rw [hm,f,u,h₀] at ha
  rw [hm,f,v,h₀] at hb
  exact ⟨ht,h₁,Prod.ext h₀ hr,Prod.ext (by dsimp;linear_combination ha)
    (by dsimp;linear_combination hb),h₃⟩

end Clock

end Fourth

end J2.Seven360
