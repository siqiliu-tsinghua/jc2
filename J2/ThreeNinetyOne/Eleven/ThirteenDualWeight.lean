module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualZoom

/-! # Control of all dropped monomials after the second scaling -/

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

variable {ε : K} {R : ResidueField O}

def extra (m : Mon) :=
  m.2.2.1+2*m.2.2.2.1+2*m.2.2.2.2.1+3*m.2.2.2.2.2.1+3*m.2.2.2.2.2.2

def order (m : Mon) := level m+extra m

def factor (ξ : Point K) (ε : K) (n k : ℕ) := ε^k/ξ.t^n

def axisPoint (a b c i : K) : Point K := ⟨0,1,a,b,c,i,0⟩

theorem move_scale (ht : a ≠ 0) (he : ε ≠ 0) {l w : ℕ} (hl : n ≤ l) (hw : n+k ≤ l+w) :
    ε^k/a^n = (ε*a)^(l-n)*(ε⁻¹)^(l+w-(n+k))*(ε^w/a^l) := by
  rw [mul_pow,inv_pow,← div_eq_mul_inv]
  have hn := Nat.sub_add_cancel hl
  have hg := Nat.sub_add_cancel hw
  field_simp
  simp only [← pow_add]
  rw [show k+(l+w-(n+k)) = l-n+w by omega, pow_add, ← hn]
  rw [show l-n+n-n = l-n by omega, pow_add]
  ring

namespace Zoom
variable (zz : Zoom O ξ ε R A B Q I)
include zz

theorem monomial (m : Mon) :
    Red O (factor ξ ε (level m) (extra m)*ξ.value m) ((axisPoint A B Q I).value m) := by
  obtain ⟨s,t,a,b,c,i,j⟩ := m
  have ht : Red O (ξ.t/ξ.t) 1 := by rw [div_self zz.tn]; exact Red.one O
  convert ((((((zz.s.pow s).mul (ht.pow t)).mul (zz.a.pow a)).mul (zz.b.pow b)).mul
    (zz.c.pow c)).mul (zz.j.pow i)).mul (zz.k.pow j) using 1
  · simp only [factor,extra,level,Point.value,pow_add,pow_mul,mul_pow,div_eq_mul_inv]
    ring
  rfl

theorem at_level (m : Mon) (hn : n ≤ level m) (hk : n+k ≤ order m) :
    Red O (factor ξ ε n k*ξ.value m) (R^(level m-n)*0^(order m-(n+k))*(axisPoint A B Q I).value m) := by
  have ht := ((zz.x.pow (level m-n)).mul (zz.small.pow (order m-(n+k)))).mul (zz.monomial m)
  rw [← mul_assoc] at ht
  unfold factor
  rw [move_scale zz.tn zz.nz hn (show n+k ≤ level m+extra m from hk)]
  exact ht

theorem omit_term (m : Mon) (hn : n ≤ level m) (hk : n+k < order m) :
    Red O (factor ξ ε n k*ξ.value m) 0 := by
  simpa only [zero_pow (show order m-(n+k) ≠ 0 by omega),mul_zero,zero_mul] using
    zz.at_level m hn hk.le

end Zoom

namespace Axis
variable (ax : Axis O h v z ξ δ T F) (zz : Zoom O ξ ε R A B Q I)
include ax zz

theorem thin (ha : Red O (δ^14*a) D) (hk : n+k ≤ 6) :
    Red O (factor ξ ε n k*a) 0 := by
  have hu := Fold.lower ax.stage.nz ax.stage.small ha (show 2*(n+k) < 14 by omega)
  have ht := ax.stage.first.t.pow (n+k)
  have he : Red O (a/ξ.t^(n+k)) 0 := by
    refine hu.solve ht (pow_ne_zero _ ax.active) ?_ (by ring)
    rw [pow_mul,mul_pow]
    have h₀ := ax.tn
    field_simp
  convert (zz.x.pow k).mul he using 1
  · have h₀ := ax.tn
    rw [pow_add,mul_pow,factor]
    field_simp
  rw [mul_zero]

theorem precision (hn : n ≤ 2) (hk : n+k ≤ 6) : Precision O h ξ (factor ξ ε n k) := by
  have h₆ := ax.stage.six.pow 7
  rw [mul_pow,← pow_mul] at h₆
  refine ⟨⟨ax.stage.src.small,ax.thin zz ax.stage.seven hk,?_⟩,ax.thin zz h₆ hk⟩
  intro m _ hd
  exact zz.omit_term m (by unfold useMon at hd; omega)
    (by unfold order extra level; unfold useMon fine level at hd; omega)

end Axis

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
