module

public import J2.Eightfold.Place

/-! # Ordinates of the linear quotient in the chosen coordinates -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K} {r s d t : K}

namespace Pencil

def scale (r s c : K) := 7*c*r^2*s^2

def leftY (r s c e : K) := (7-e*r)*c*r^2 + 49*s*r^2*s^2

def rightY (r s c e : K) := (e*s-7)*c*s^2 - 49*r*r^2*s^2

def centerY (r s c f : K) := (f-7*r)*c*r^2 - (f-7*s)*c*s^2

theorem ordinates (p : Pencil F V B D u v w h l m) (q : Place F V u v w r s d t)
    (a : Coords r s l m c e f) :
    let U := V /ₘ F
    scale r s c*d*U.eval u = t*leftY r s c e ∧
    scale r s c*d*U.eval v = t*rightY r s c e ∧
    scale r s c*d*U.eval w = t*centerY r s c f := by
  have h₀ : tagShift l l 0 := by simp [tagShift]
  have hx := p.left.slope p.roots p.unit p.middle p.last p.small h₀ a.left
  have hy := p.middle.slope p.roots.rotate p.unit p.last p.left p.small a.left h₀
  have hz := p.last.slope p.roots.rotate.rotate p.unit p.left p.middle p.small a.right a.right
  rw [q.first,q.second,q.third,q.x,q.y] at hx hy hz
  dsimp only
  rw [q.x,q.y,← a.total]
  unfold scale leftY rightY centerY
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ q.dn
  · linear_combination 7*r^2*hx
  · linear_combination 7*s^2*hy
  · linear_combination -7*(r^2+s^2)*hz

omit [CharZero K] in
theorem affine (p : Pencil F V B D u v w h l m) : ∃ a b : K, a ≠ 0 ∧
    ∀ x, (V /ₘ F).eval x = a*x+b := by
  let U := V /ₘ F
  have hd : U.natDegree = 1 := by
    unfold U
    rw [natDegree_divByMonic _ p.roots.monic,p.quartic,p.roots.degree]
  have hc : U.coeff 1 ≠ 0 := by
    have hn : U ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; contradiction
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr hn
  refine ⟨_,U.coeff 0,hc,?_⟩
  intro x
  change U.eval x = _
  conv_lhs => rw [U.as_sum_range_C_mul_X_pow,hd]
  simp [Finset.sum_range_succ,add_comm]

theorem compatibility (p : Pencil F V B D u v w h l m) (q : Place F V u v w r s d t)
    (a : Coords r s l m c e f) :
    (r^2+s^2)*centerY r s c f-r^2*leftY r s c e-s^2*rightY r s c e = 0 ∧
    rightY r s c e ≠ leftY r s c e := by
  obtain ⟨hx,hy,hz⟩ := p.ordinates q a
  obtain ⟨A,B,hA,he⟩ := p.affine
  rw [he] at hx hy hz
  constructor
  · apply mul_left_cancel₀ q.tn
    rw [q.x] at hx
    rw [q.y] at hy
    linear_combination -(r^2+s^2)*hz + r^2*hx + s^2*hy
  · intro hn
    have hc : c ≠ 0 := by
      rw [← a.total]
      apply mul_ne_zero (by norm_num)
      intro h₀
      exact p.roots.uv (by rw [q.x,q.y]; linear_combination -d*h₀)
    have hk : scale r s c ≠ 0 := by
      have := q.rn
      have := q.sn
      unfold scale
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc)
        (pow_ne_zero _ q.rn)) (pow_ne_zero _ q.sn)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hk q.dn) hA) (sub_ne_zero.mpr p.roots.uv)
    linear_combination hx-hy-t*hn

end Pencil

end J2.Eightfold
