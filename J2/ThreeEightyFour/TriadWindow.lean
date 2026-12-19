module

public import J2.ThreeEightyFour.TriadCommon
import J2.Residue.LinearWeight

/-! # Finite coordinates after substitution at a triple orbit -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Place
omit [CharZero K] [IsAlgClosed K]

structure View (p : Place K) (P : Plane K) (L : ℤ) (R : Plane K) : Prop where
  bound : Bound (mixed 8 3) (translateX p.a P) L
  value : p.window L P = R

variable {p : Place K} {L M : ℤ}

theorem View.mul (h : p.View P L R) (k : p.View Q M S) :
    p.View (P*Q) (L+M) (R*S) := by
  refine ⟨by rw [map_mul]; exact h.bound.mul k.bound,?_⟩
  rw [← h.value,← k.value]
  simp only [window,move,center,map_mul,h.bound.reindex_mul k.bound]

theorem View.pow (h : p.View P L R) (i : ℕ) :
    p.View (P^i) (i*L) (R^i) := by
  refine ⟨by rw [map_pow]; exact h.bound.pow i,?_⟩
  rw [← h.value]
  simp only [window,move,center,map_pow,h.bound.reindex_pow]

theorem View.add (h : p.View P L R) (k : p.View Q L S) :
    p.View (P+Q) L (R+S) := by
  refine ⟨by rw [map_add]; exact h.bound.add k.bound,?_⟩
  rw [← h.value,← k.value]
  simp only [window,move,center,map_add]

theorem View.sub (h : p.View P L R) (k : p.View Q L S) :
    p.View (P-Q) L (R-S) := by
  refine ⟨by rw [map_sub]; exact h.bound.sub k.bound,?_⟩
  rw [← h.value,← k.value]
  simp only [window,move,center,map_sub]

theorem View.raise (h : p.View P L R) (hl : L ≤ M) :
    p.View P M (x K^(2*(M-L).toNat)*R) :=
  ⟨h.bound.mono hl, by rw [window_raise h.bound hl,h.value]⟩

theorem view_C (p : Place K) (c : K) :
    p.View (MvPolynomial.C c) 0 (MvPolynomial.C c) := by
  constructor
  · rw [translateX,subst_C]
    exact bound_C _ _
  simp [window,translateX,move,center,zoom,reindex_C]

theorem view_X (p : Place K) :
    p.View (x K) 0 (x K^6 + MvPolynomial.C p.a) := by
  have h : Bound (mixed 8 3) (x K) (-3) := bound_x _ _
  have g : reindex (mixed 8 3) 0 1 (x K) = x K^3 := by
    rw [h.reindex_raise (t := 0) (by decide),show reindex (mixed 8 3) (-3) 1 (x K) = 1
      from reindex_x K (mixed 8 3),mul_one]
    rfl
  constructor
  · rw [translateX,subst_x]
    exact (h.mono (by decide)).add (bound_C _ _)
  simp [window,translateX,move,center,zoom,g,reindex_C,← pow_mul]

theorem view_along (p : Place K) (g : K[X]) :
    ∃ R, p.View (along g) 0 (MvPolynomial.C (g.eval p.a) + x K^6*R) := by
  induction g using Polynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    simpa using view_C p c
  | add f g hf hg =>
    obtain ⟨R,hr⟩ := hf
    obtain ⟨S,hs⟩ := hg
    refine ⟨R+S,?_⟩
    rw [map_add,eval_add,map_add]
    convert hr.add hs using 1
    ring
  | monomial i c ih =>
    obtain ⟨R,hr⟩ := ih
    refine ⟨MvPolynomial.C ((C c*X^i).eval p.a) + R*(x K^6+MvPolynomial.C p.a),?_⟩
    rw [pow_succ,← mul_assoc,map_mul,along_X,eval_mul,eval_X]
    have ht : p.View _ 0 _ := hr.mul (view_X p)
    simp only [map_mul] at ht ⊢
    convert ht using 1
    ring

theorem view_D (h : Root b p.a d) :
    p.View (along (base b)) (-3) (x K^6 + MvPolynomial.C d) := by
  have hx : Bound (mixed 8 3) (x K) (-3) := bound_x _ _
  have ht : Bound (mixed 8 3) (x K+MvPolynomial.C d) 0 :=
    (hx.mono (by decide)).add (bound_C _ _)
  have g : reindex (mixed 8 3) (-3) 1 (x K) = 1 := reindex_x K (mixed 8 3)
  have e : reindex (mixed 8 3) 0 1 (x K) = x K^3 := by
    rw [hx.reindex_raise (t := 0) (by decide),g,mul_one]
    rfl
  constructor
  · rw [translateX_along,h,map_mul,map_add,along_X,along_C]
    exact hx.mul ht
  unfold window
  rw [translateX_along,h,map_mul,map_add,along_X,along_C,
    show (-3:ℤ) = -3+0 by decide,hx.reindex_mul ht]
  simp [move,center,zoom,e,g,reindex_C,← pow_mul]

theorem view_Y (p : Place K) : p.View (y K) 8
    (MvPolynomial.C p.z + MvPolynomial.C p.e*x K^2 + x K^3*y K) := by
  have hy : reindex (mixed 8 3) 8 1 (y K) = y K := by
    simpa using reindex_ypow K (mixed 8 3) 1
  constructor
  · rw [translateX,subst_y]
    exact bound_y _ _
  simp [window,translateX,move,center,zoom,shiftY,hy]
  ring

end Place

end J2.ThreeEightyFour.Triad
