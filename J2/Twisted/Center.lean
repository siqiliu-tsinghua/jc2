module

public import J2.Twisted.Bracket
public import J2.Univariate.Change

/-! # Centered pair and the common root in the exceptional fiber -/

@[expose] public section
noncomputable section
namespace J2.Twisted
variable {K : Type*} [Field K] {P Q U : Plane K} {d n : ℕ} {h m : Polynomial K}

def Mark (h m : Polynomial K) (P Q : Plane K) : Prop :=
  h.eval 0 = 0 →
    (border P).eval (m.eval 0) = 0 ∧ (border Q).eval (m.eval 0) = 0 ∧
    (Polynomial.derivative (border Q)).eval (m.eval 0) = 0

structure Pair (P Q : Plane K) (d : ℕ) (h m : Polynomial K) (A B D : K) : Prop where
  left : MonicY P (2*d)
  right : MonicY Q (3*d)
  center : slice P (2*d-1) = 0
  an : A ≠ 0
  bn : B ≠ 0
  cap : d = 2 → h.natDegree = 2 → m.natDegree ≤ 4
  eqn : br h 2 3 P Q = rhs h m A B D
  mark : Mark h m P Q

def moveBy (m : Polynomial K) := subst (x K) (moveY m)

theorem monic_move (hp : MonicY P n) (m : Polynomial K) : MonicY (moveBy m P) n :=
  ⟨hp.bound.subst (bound_x _ _) (bound_moveY _),(hp.bound.slice_moveY m).trans hp.top⟩

open Polynomial in
theorem fiber (P : Plane K) (m : Polynomial K) :
    border (moveBy m P) = (border P).comp (X-C (m.eval 0)) := by
  rw [moveBy,border_subst,moveY,map_sub,border_y,border_along]

open Polynomial in
theorem mark_of_scale {F G : Plane K} (hh : h ≠ 0) (hp : Scaled F P 2 d h) (hq : Scaled G Q 3 d h)
    (m : Polynomial K) : Mark h m (moveBy m P) (moveBy m Q) := by
  intro hz
  simp only [fiber,derivative_comp,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_comp,eval_sub,eval_X,eval_C,sub_self,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp only [Nat.cast_zero,zero_add,mul_one,and_self,hp.zero hh hz (by decide : 2*0 < 2),hq.zero hh hz (by decide : 2*0 < 3),
    hq.zero hh hz (by decide : 2*1 < 3)]

theorem center_of_monic [CharZero K] (hp : MonicY P (n+1)) :
    ∃ m : Polynomial K, m.natDegree ≤ (slice P n).natDegree ∧ slice (moveBy m P) n = 0 := by
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨Polynomial.C ((n:K)+1)⁻¹ * slice P n,?_,?_⟩
  · simpa using (Polynomial.natDegree_mul_le (p := Polynomial.C ((n:K)+1)⁻¹) (q := slice P n))
  rw [moveBy,hp.bound.slice_moveY_next hp.top,← mul_assoc]
  have h₁ : ((n:Polynomial K)+1)*Polynomial.C ((n:K)+1)⁻¹ = 1 := by
    rw [← map_natCast (Polynomial.C : K →+* Polynomial K),← map_one (Polynomial.C : K →+* Polynomial K),
      ← map_add,← map_mul,mul_inv_cancel₀ hn,map_one]
  rw [h₁,one_mul,sub_self]

theorem Raw.pair [CharZero K] (g : Raw P Q d h) (hd : 1 ≤ d) (hh : h ≠ 0) :
    ∃ (U V : Plane K) (m : Polynomial K) (A B D : K), Pair U V d h m A B D := by
  obtain ⟨U,a,ha,hu⟩ := g.left.scale hd hh
  obtain ⟨V,b,hb,hv⟩ := g.right.scale hd hh
  obtain ⟨A,B,D,hA,hB,hj⟩ := g.source
  have hm := hu.monic
  rw [show 2*d = 2*d-1+1 by omega] at hm
  obtain ⟨m,hdeg,hm'⟩ := center_of_monic hm
  refine ⟨_,_,m,_,_,a*b*D,monic_move hu.monic m,monic_move hv.monic m,hm',
    mul_ne_zero (mul_ne_zero ha hb) hA,mul_ne_zero (mul_ne_zero ha hb) hB,
    ?_,?_,mark_of_scale hh hu hv m⟩
  · rintro rfl h₂
    exact hdeg.trans (hu.cap h₂ g.cap)
  · rw [moveBy,move,change_source hh hu hv hj]
    simp [rhs,moveY,subst_along]

end J2.Twisted
