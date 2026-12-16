module

public import J2.TwinFour.Source

/-! # The sixth source row forces the coefficient of the fourth odd row to be nonzero -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

theorem F_head : Head q.F 2 1 := by
  have hx := Head.horizontal (K := K)
  have ht := ((hx.mul hx).sub (Head.lower ((Head.scalar q.drift).mul hx).bound
    (show 0+1 < 1+1 by decide))).sub
      (Head.lower (bound_y K (axis 0)) (show 0 < 1+1 by decide))
  simpa only [F,sq,one_mul,sub_zero] using ht

theorem D_head : Head q.D 4 1 := by
  have hx := Head.horizontal (K := K)
  have hl := (((Head.scalar 4).mul (Head.scalar q.left)).mul (Head.scalar q.right)).mul hx
  have hh := (q.F_head.mul q.F_head).sub (Head.lower hl.bound (by decide))
  simpa only [D,sq,map_ofNat,one_mul,sub_zero] using hh

theorem rad_head : Head q.rad 3 2 := by
  have hx := Head.horizontal (K := K)
  have ha := ((Head.scalar 2).mul hx).sub (Head.lower (Head.scalar q.drift).bound (by decide))
  have hl := ((Head.scalar 2).mul (Head.scalar q.left)).mul (Head.scalar q.right)
  have hh := (ha.mul q.F_head).sub (Head.lower hl.bound (by decide))
  simpa only [rad,map_ofNat,mul_one,sub_zero] using hh

theorem even_top (hp : Bound (axis 0) P 2) (hb : Bound (axis 0) B 1) :
    coeffX (q.evenPart P B) 6 =
      2*coeffX P 2*derivative (coeffX B 1)-3*derivative (coeffX P 2)*coeffX B 1 := by
  have h := Head.self (n := 2) hp
  have k := Head.self (n := 1) hb
  have hs := (Head.lower (q.F_head.mul h.dx).bound (show 2+1 < 3+2 by decide)).add
    (q.rad_head.mul h.dy)
  have ht := ((q.D_head.mul (h.jac21 k)).sub (hs.mul k)).row
  rw [evenPart,ht]
  ring

theorem even_source_top (a b c k : K) :
    coeffX (q.evenSource a b c k) 6 = C (k*(a^3+3*b^2*a)) := by
  have hl := ((Head.scalar a).mul q.F_head).add (Head.lower (Head.scalar c).bound (by decide))
  have ht := (Head.scalar k).mul (((hl.mul hl).mul hl).add
    (((Head.scalar (3*b^2)).mul hl).mul q.D_head))
  have he := ht.row
  rw [evenSource,affine,pow_succ,sq,he]
  simp only [map_mul,map_add,map_pow]
  ring

variable [CharZero K]

theorem subleading (hf : f.natDegree = 8) (hg : g.natDegree ≤ 11)
    (he : 2*f*derivative g-3*derivative f*g = C c) : g = 0 ∧ c = 0 := by
  have ht : g.natDegree = 0 := by
    by_contra hn
    have hv := Quartic.leading (A := f) (N := g) (F := -C c) 3 2 (by omega) (by omega)
      (by norm_num;linear_combination -he) (by rw [natDegree_neg,natDegree_C];omega)
    omega
  have hg' : g = 0 := by
    by_contra hn
    have hd : derivative g = 0 := by rw [eq_C_of_natDegree_eq_zero ht,derivative_C]
    have hp : (derivative f).natDegree = 7 := by rw [natDegree_derivative,hf]
    have hx : derivative f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (derivative f).natDegree by omega)
    rw [hd,mul_zero,zero_sub] at he
    have hv := congrArg natDegree he
    rw [natDegree_neg,natDegree_mul (mul_ne_zero (by norm_num) hx) hn,
      natDegree_mul (by norm_num) hx,natDegree_C] at hv
    omega
  rw [hg',map_zero,mul_zero,mul_zero,sub_zero] at he
  exact ⟨hg',C_eq_zero.mp he.symm⟩

theorem odd_unit (hp : Box P Q 0 7) (hb : Box A B 1 11) (hn : a-b ≠ 0) (hk : J ≠ 0)
    (he : q.evenPart P B = q.evenSource a b c J) :
    J*(3*b*a^2+b^3) ≠ 0 := by
  have hv := q.even_top hp.first hb.second
  rw [he,q.even_source_top] at hv
  have hh := (subleading hp.top (coeff_bound hb.low 1) hv.symm).2
  intro hz
  apply mul_ne_zero hk (pow_ne_zero 3 hn)
  linear_combination hh-hz

end Atlas

end J2.TwinFour
