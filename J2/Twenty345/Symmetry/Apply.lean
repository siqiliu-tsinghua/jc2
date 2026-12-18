module

public import J2.Twenty345.Symmetry.Force
public import J2.Twenty345.Symmetry.Forms

/-! # The linked affine factors force all three node polynomials to have fifth-power symmetry -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Symmetry
open Polynomial ClockReduction TwoFiftyFive.Triple Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
    {s : Finset K} {m : K → ℕ} {c v j s₀ u p q b k h : K} {f A U : K[X]}

private def clock (T W H : K[X]) :=
  7*derivative T*W*H - T*derivative W*H - 5*T*W*derivative H

omit [CharZero K] in
private theorem normalized (g : Link f s m j c A U v) (z a d : K) :
    clock ((nodes (group f 3)).comp (X+C z)) (C a*(part s id m 1).comp (X+C z))
      (C d*(part s id m 0).comp (X+C z)) = C (a*d*j) := by
  have he : clock (nodes (group f 3)) (part s id m 1) (part s id m 0) = C j := by
    simpa [bracket,clock,g.triples,Column.empty g.shape] using g.equation
  have hh : clock ((nodes (group f 3)).comp (X+C z)) ((part s id m 1).comp (X+C z))
      ((part s id m 0).comp (X+C z)) = C j := by
    simpa [clock,derivative_comp] using congrArg (compRingHom (X+C z)) he
  simp only [clock,derivative_C_mul,map_mul] at hh ⊢
  linear_combination C a*C d*hh

omit [CharZero K] in
private theorem recover {H : K[X]} {a r t : K} {n i : ℕ}
    (h : H.coeff n = 1) (ha : a ≠ 0) (hi : n ≠ i)
    (he : C a*H = C r*X^n+C t*X^i) :
    ∃ l : K, H = X^n+C l*X^i := by
  have hh := congrArg (fun P : K[X] => P.coeff n) he
  rw [coeff_C_mul,h,mul_one,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
    ite_eq_right hi,add_zero] at hh
  refine ⟨a⁻¹*t,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [he,← hh,mul_add,← mul_assoc (C a) (C _),← map_mul,mul_inv_cancel_left₀ ha]

theorem apply_link (g : Link f s m j c A U v)
    (hT : (nodes (group f 3)).comp (X+C (s₀+u)) = F u p q b)
    (hA : A = C k*(X-C (s₀+u))) (hU : U = C h*(X-C (s₀-u))) :
    u = 0 ∧ p = 0 ∧ q = 0 ∧ ∃ l g₀ : K,
      (part s id m 1).comp (X+C s₀) = X^5+C l ∧
      (part s id m 0).comp (X+C s₀) = X*(X^5+C g₀) := by
  obtain ⟨a,d,B,C₀,D,ha,hd,hB,hL,hG⟩ := Interpolate.forms g hT hA hU
  have he := normalized g (s₀+u) a d
  rw [hT,hL,hG] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := force u p q b B C₀ D (a*d*j)
    (mul_ne_zero (mul_ne_zero ha hd) g.source) hB he
  rw [add_zero] at hL hG
  have hm (i : ℕ) : ((part s id m i).comp (X+C s₀)).Monic :=
    (part_monic ..).comp (monic_X_add_C _) (by simp)
  have hh (i : ℕ) : ((part s id m i).comp (X+C s₀)).natDegree = num s m i := by
    rw [natDegree_comp,part_degree,natDegree_X_add_C,mul_one]
  obtain ⟨l,hl⟩ := recover (Interpolate.leading (hm 1) ((hh 1).trans g.shape.singles))
    ha (by decide : 5 ≠ 0) (r := 1+B) (t := B*b) (by rw [hL];simp [L,F];ring)
  obtain ⟨w,hw⟩ := recover (Interpolate.leading (hm 0) ((hh 0).trans g.shape.extra))
    hd (by decide : 6 ≠ 1) (r := 1+C₀) (t := C₀*b) (by rw [hG];simp [G,F];ring)
  exact ⟨rfl,rfl,rfl,l,w,by simpa using hl,by rw [hw];ring⟩

end J2.Twenty345.Symmetry
