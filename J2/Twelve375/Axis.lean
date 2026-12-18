module

public import J2.Twelve375.Split
public import J2.Light.Lift

/-! # Reversing the common arc into a polynomial of total degree at most three times the exponent -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

structure Jet (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K

def Jet.ofPoly (f : Polynomial K) : Jet K :=
  ⟨f.coeff 4,f.coeff 3,f.coeff 2,f.coeff 1,f.coeff 0⟩

namespace Jet
variable (t : Jet K)

def initial : K[X] :=
  C t.e+C t.d*X^1+C t.c*X^2+C t.b*X^3+C t.a*X^4

def curve := x K^5*y K+along t.initial

def liftY := y K + MvPolynomial.C t.a*x K^2 + MvPolynomial.C t.b*x K^3 +
    MvPolynomial.C t.c*x K^4 + MvPolynomial.C t.d*x K^5 + MvPolynomial.C t.e*x K^6

def flipped (k : ℕ) (P : Plane K) :=
  subst (x K) t.liftY (reindex (dir 1 6) (↑(18*k:ℕ)) 1 (turn (↑(15*k:ℕ)) P))

theorem truncate (f : Polynomial K) : X^5 ∣ (ofPoly f).initial - f := by
  rw [X_pow_dvd_iff]
  intro i hi
  interval_cases i <;> simp [initial,ofPoly,coeff_add,coeff_sub,coeff_C]

theorem deep (h : Light.Deep 5 m (translateY f P)) :
    x K^m ∣ subst (x K) (ofPoly f).curve P := by
  have hd := map_dvd along (truncate f)
  rw [map_pow,along_X,map_sub] at hd
  have he := h.subst_dvd (dvd_refl (x K)) (dvd_add (dvd_mul_right _ (y K)) hd)
  rw [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,
    add_assoc,sub_add_cancel] at he
  exact he

theorem curve_bound : Bound ordinary t.curve 6 := by
  have hx := bound_x K ordinary
  have hy := bound_y K ordinary
  unfold curve initial
  simp only [map_add,map_mul,map_pow,along_C,along_X]
  refine ((hx.pow 5).mul hy).add ?_
  exact (((((bound_C ordinary t.e).mono (by decide)).add (((hx.pow 1).C_mul t.d).mono
    (by decide))).add (((hx.pow 2).C_mul t.c).mono (by decide))).add
    (((hx.pow 3).C_mul t.b).mono (by decide))).add (((hx.pow 4).C_mul t.a).mono (by decide))

theorem lift_curve : reindex ordinary 6 1 t.curve = t.liftY := by
  have hh (i : ℕ) (u : K) : reindex ordinary 6 1 (MvPolynomial.C u*x K^i) =
      MvPolynomial.C u*x K^(6-i) := by
    simpa [ordinary,show (6-(i:ℤ)).toNat = 6-i by omega] using reindex_xy ordinary 6 i 0 u
  have hv : reindex ordinary 6 1 (x K^5*y K) = y K := by
    simpa [ordinary] using reindex_xy ordinary 6 5 1 (1:K)
  simp only [curve,initial,map_add,map_mul,map_pow,along_X,along_C,hv,hh,reindex_C,liftY]
  norm_num
  ring

end Jet

theorem Window.bound (h : Window P k z) :
    Bound (dir 1 6) (turn (↑(15*k:ℕ)) P) (↑(18*k:ℕ)) := by
  intro d hd
  obtain ⟨m,hm,rfl⟩ := turn_hit hd
  have ht := h.total _ hm
  have hs := h.slope _ hm
  rw [wt_ordinary,degree_pair] at ht
  rw [wt_inward] at hs
  rw [wt_dir,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem Window.reduced (h : Window P k z)
    (ha : Light.Deep 5 (15*k) (translateY f (turn (↑(15*k:ℕ)) P))) :
    Bound ordinary ((Jet.ofPoly f).flipped k P) (↑(3*k:ℕ)) := by
  have hx : Bound ordinary (x K) (dir 1 6 0) := bound_x _ _
  have hq := (Jet.ofPoly f).curve_bound
  have hs := h.bound.reindex_subst hx hq (i := 1) (by
    rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_ordinary,degree_pair])
  rw [dir_one,Jet.lift_curve] at hs
  unfold Jet.flipped
  rw [← hs]
  intro d hd
  obtain ⟨m,hm,rfl⟩ := reindex_hit hd
  have hu := x_order_le (Jet.deep ha) hm
  have hv := h.bound.subst hx hq _ hm
  rw [wt_ordinary,degree_pair] at hv
  rw [wt_ordinary,degree_pair,idx_left,idx_right,wt_ordinary,degree_pair]
  omega

end J2.Twelve375
