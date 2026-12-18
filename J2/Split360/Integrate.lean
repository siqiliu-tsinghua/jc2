module

public import J2.Lower.Exact

/-! # A rational primitive with no possible finite pole -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {B N L R S : K[X]} {z : K}

def RegularEquation (L R : K[X]) : Prop :=
  ∀ z : K, L.eval z = 0 → ∀ n : ℕ, 0 < n → (n:K)*(derivative L).eval z ≠ R.eval z

theorem RegularEquation.common (hr : RegularEquation L R)
    (hb : B ≠ 0) (hz : B.IsRoot z)
    (h : L*(derivative N*B-N*derivative B)+R*N*B=S*B^2) :
    N.IsRoot z := by
  by_contra hn
  change N.eval z ≠ 0 at hn
  obtain ⟨g,hg,hg'⟩ := order_factor hb z
  let D := X-C z
  let n := B.rootMultiplicity z
  have hd := X_sub_C_ne_zero z
  have hD : D.eval z = 0 := by simp [D]
  have hm : 0 < n := (rootMultiplicity_pos hb).mpr hz
  change B = D^n*g at hg
  have hB : D*derivative B = D^n*((n:K[X])*g+D*derivative g) := at_order_derivative hg
  have hx : L*(D*derivative N*g-N*((n:K[X])*g+D*derivative g))+
      D*R*N*g=D*S*g*B := by
    apply mul_left_cancel₀ (pow_ne_zero n hd)
    rw [show X - C z = D from rfl]
    calc
      _ = L*(D*derivative N*B-N*(D*derivative B))+D*R*N*B := by
        rw [hB,hg]; ring
      _ = D*S*B^2 := by linear_combination D*h
      _ = _ := by rw [hg]; ring
  have hl : L.eval z = 0 := by
    have ht := congrArg (eval z) hx
    simp only [eval_add,eval_mul,eval_sub,hD,eval_natCast] at ht
    apply mul_right_cancel₀ (mul_ne_zero hn (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hg'))
    linear_combination -ht
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr (show L.IsRoot z from hl)
  have hy : A*(D*derivative N*g-N*((n:K[X])*g+D*derivative g))+
      R*N*g=S*g*B := by
    apply mul_left_cancel₀ (show D ≠ 0 from hd)
    rw [hA] at hx
    change D*A*_+_= _ at hx
    linear_combination hx
  have ht := congrArg (eval z) hy
  simp only [eval_add,eval_mul,eval_sub,hD,eval_natCast,show B.eval z=0 from hz] at ht
  apply hr z hl n hm
  rw [hA,derivative_mul,derivative_X_sub_C,eval_add,eval_mul,eval_mul,eval_one,one_mul,
    eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  apply mul_right_cancel₀ (mul_ne_zero hn hg')
  linear_combination -ht

theorem RegularEquation.integrate [IsAlgClosed K] (hr : RegularEquation L R)
    (hb : B ≠ 0) (h : L*(derivative N*B-N*derivative B)+R*N*B=S*B^2) :
    ∃ U : K[X], L*derivative U+R*U=S := by
  induction nd : B.natDegree using Nat.strong_induction_on generalizing B N with
  | h n ih =>
    by_cases hn : n = 0
    · obtain ⟨c,hc⟩ : ∃ c : K, B = C c := ⟨_,eq_C_of_natDegree_eq_zero (nd.trans hn)⟩
      have hc' : c ≠ 0 := by intro h₀; simp [hc,h₀] at hb
      let U := C c⁻¹*N
      have hu : N = B*U := by
        rw [hc,show U = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ hc',map_one,one_mul]
      refine ⟨U,mul_left_cancel₀ (pow_ne_zero 2 hb) ?_⟩
      rw [hu,derivative_mul] at h
      linear_combination h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root B (degree_ne_of_natDegree_ne (nd ▸ hn))
    obtain ⟨T,ht⟩ := dvd_iff_isRoot.mpr (hr.common hb hz h)
    obtain ⟨U,hu⟩ := dvd_iff_isRoot.mpr hz
    have hd := X_sub_C_ne_zero z
    have hU : U ≠ 0 := by intro h₀; simp [hu,h₀] at hb
    rw [hu,natDegree_mul hd hU,natDegree_X_sub_C] at nd
    apply ih U.natDegree (by omega) (N:=T) hU _ rfl
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [hu,ht,derivative_mul,derivative_mul] at h
    linear_combination h

end J2.Split360
