module

public import J2.TwentyFour396.Light
import J2.Factors

/-! # Transport of the two simple sites under T = ε³ t -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {c A B : K} {w : Weight} {m n : ℤ}

def turned : Plane K →ₐ[K] Plane K := subst (y K) (x K)

theorem turned_twice (P : Plane K) : turned (turned P) = P := by
  simp [turned,subst_subst]

theorem turned_row (P : Plane K) (i : ℕ) : coeffX (turned P) i = slice P i := by
  simp [turned,coeffX,subst_subst]

theorem scaled_eq (hp : Bound heavy P (-21)) :
    subst (x K*y K^3) (y K) P = y K^21 * turned (scaled 3 P) := by
  rw [scaled,P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he := hp d hd
  rw [wt_pair] at he
  change ↑(d 0)*(-3:ℤ)+↑(d 1)*(-1) ≤ -21 at he
  rw [reindex_term,monomial_pair,turned,map_mul,map_mul,map_pow,map_pow,subst_C,
    subst_x,subst_y,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,heavy,wt_dir,mul_pow,
    ← pow_mul,mul_assoc (x K^_),← pow_add,mul_comm (y K^_) (x K^_),
    mul_left_comm (y K^21) (C _),mul_left_comm (y K^21) (x K^_),← pow_add]
  congr 3
  omega

theorem top_drop (hp : Top w P m) (h : Bound w (P*Q) n) : Bound w Q (n-m) := by
  by_cases hz : Q = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨i,hi⟩ := top_exists w hz
  have := (hp.mul hi).le h
  exact hi.bound.mono (by omega)

def first (c A : K) := A*c^3

def second (c A B : K) := A*(3*c^2*first c A)+B*c^6

theorem walk_top (hc : c ≠ 0) (A B : K) : Top light (walk c A B) 0 := by
  have hx : Bound light (x K) (-3) := bound_x _ _
  have hy : Bound light (y K) (-8) := bound_y _ _
  have ht : Bound light (walk c A B-C c) (-3) := by
    rw [show walk c A B-C c = y K+C A*x K+C B*x K^2 by unfold walk; ring]
    exact ((hy.mono (by decide)).add (hx.C_mul _)).add (((hx.pow 2).C_mul _).mono (by decide))
  have hh := ht.face_zero (by decide : (-3:ℤ) < 0)
  rw [map_sub,sub_eq_zero] at hh
  refine ⟨?_,by rw [hh]; exact (top_C light hc).ne⟩
  simpa using (ht.mono (by decide : (-3:ℤ) ≤ 0)).add (bound_C light c)

theorem walk_delta (c A B : K) :
    let E := walk c (first c A) (second c A B)
    let T := x K*E^3
    Bound light (E-C c-C A*T-C B*T^2) (-8) := by
  let E := walk c (first c A) (second c A B)
  let G := y K+C (second c A B)*x K^2
  let F := C (first c A)*x K+G
  have hx : Bound light (x K) (-3) := bound_x _ _
  have hy : Bound light (y K) (-8) := bound_y _ _
  have hg : Bound light G (-6) := (hy.mono (by decide)).add ((hx.pow 2).C_mul _)
  have hf : Bound light F (-3) := (hx.C_mul _).add (hg.mono (by decide))
  have he : E = C c+F := by unfold E walk F G; ring
  have hp : Bound light (E^3-C c^3-C (3*c^2*first c A)*x K) (-6) := by
    rw [show E^3-C c^3-C (3*c^2*first c A)*x K =
        C (3*c^2)*G+F^2*(C (3*c)+F) by
      rw [he]; simp only [F,map_mul,map_pow,map_ofNat]; ring]
    exact (hg.C_mul _).add ((hf.pow 2).mul ((bound_C _ _).add (hf.mono (by decide))))
  have hq : Bound light (E^6-C c^6) (-3) := by
    rw [show E^6-C c^6 = F*(E^2+C c*E+C c^2)*(E^3+C c^3) by rw [he]; ring]
    exact (hf.mul (nonpos _ 8 3)).mul (nonpos _ 8 3)
  change Bound light (E-C c-C A*(x K*E^3)-C B*(x K*E^3)^2) _
  rw [show E-C c-C A*(x K*E^3)-C B*(x K*E^3)^2 =
      y K-C A*x K*(E^3-C c^3-C (3*c^2*first c A)*x K)-C B*x K^2*(E^6-C c^6) by
    simp only [E,walk,second,first,map_mul,map_pow,map_add,map_ofNat]; ring]
  exact (hy.sub (((hx.C_mul _).mul hp).mono (by decide))).sub
    ((((hx.pow 2).C_mul _).mul hq).mono (by decide))

theorem scaled_light (hp : Bound heavy P (-21)) (hc : c ≠ 0)
    (hu : Bound light (move c A B P) (-24)) :
    Bound light (move c (first c A) (second c A B) (turned (scaled 3 P))) (-24) := by
  let E := walk c (first c A) (second c A B)
  let T := x K*E^3
  let V := E-C c-C A*T-C B*T^2
  have he : Top light E 0 := walk_top hc _ _
  have ht : Bound light T (-3) := (bound_x K light).mul (he.pow 3).bound
  have hv : Bound light V (-8) := walk_delta c A B
  have hh := hu.subst ht hv
  have hw : subst T V (walk c A B) = E := by
    simp only [walk,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,V]
    ring
  rw [move,subst_subst,subst_x,hw] at hh
  have hg := congrArg (subst (x K) E) (scaled_eq hp)
  rw [subst_subst,map_mul,map_pow,subst_y,subst_x,map_mul,map_pow,subst_y] at hg
  change subst T E P = E^21*subst (x K) E (turned (scaled 3 P)) at hg
  rw [hg] at hh
  exact top_drop (he.pow 21) hh

end J2.TwentyFour396
