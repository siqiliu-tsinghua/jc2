module

public import J2.TwoForty.Twins.Frame
public import J2.TwoForty.Twins.Weight

/-! # A quadratic test of weight six fitted to two moving centers -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {G W : Plane K} {L R E F S : Polynomial K}
    {z α β w δ ε : K} {a b n : ℕ}

open Polynomial in
theorem truncate (p : Polynomial K) (hn : 0 < n) :
    ∃ q u, q.natDegree < n ∧ p = q+Polynomial.X^n*u := by
  have hh : (Polynomial.X : Polynomial K)^n ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at this
    omega
  exact ⟨_,_,by simpa using natDegree_modByMonic_lt p (monic_X_pow n) hh,
    (modByMonic_add_div p _).symm⟩

/-- Match one prescribed root through order six and the sum of the two
prescribed roots through order three. -/
structure Fit (G : Plane K) (L R E : Polynomial K) : Prop where
  bound : Bound (dir 1 3) G 6
  error : Polynomial.X^4 ∣ E
  form : ∃ B : Plane K,
    G = (y K-along L)*(y K-along R+along E)+x K^7*B

theorem interpolate (L R : Polynomial K) : ∃ G E, Fit G L R E := by
  obtain ⟨D,T,hD,hT⟩ := truncate (L+R) (by decide : 0 < 4)
  obtain ⟨p,q,hp,hq⟩ := truncate (L*(D-L)) (by decide : 0 < 7)
  have hy : Bound (dir 1 3) (y K) 3 := bound_y _ _
  refine ⟨y K^2-along D*y K+along p,Polynomial.X^4*T,?_,dvd_mul_right _ _, -along q,?_⟩
  · have hd : Bound (dir 1 3) (along D) 3 := along_degree (n := 3) (by omega) _
    have hc : Bound (dir 1 3) (along p) 6 := along_degree (n := 6) (by omega) _
    exact (((hy.pow 2).mono (by decide)).sub ((hd.mul hy).mono (by decide))).add hc
  have he := congrArg along hT
  have hf := congrArg along hq
  simp only [map_add,map_mul,map_sub,map_pow,along_X] at he hf ⊢
  linear_combination (y K-along L)*he-hf

def centerPoly (z α : K) (F : Polynomial K) :=
  Polynomial.C z + Polynomial.C α*Polynomial.X + Polynomial.X^2*F

def liftRoot (z α : K) (F : Polynomial K) (w δ : K) :=
  centerPoly z α F + Polynomial.X^5*(Polynomial.C w+Polynomial.C δ*Polynomial.X)

theorem read_center (a b : ℕ) (z α : K) (F : Polynomial K) :
    read a b z α F (y K-along (centerPoly z α F)) = x K^a*y K := by
  have he : read a b z α F (along F) = zoom a b (along F) := by
    suffices ∀ Y : Plane K, subst (x K^b) Y (along F) = zoom a b (along F) from this _
    intro Y
    induction F using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial,zoom]
  simp only [centerPoly,map_add,map_sub,map_mul,map_pow,along_C,along_X,he]
  simp only [read,test,subst_y,subst_x,subst_C]
  ring

theorem read_liftRoot (z α : K) (F : Polynomial K) (w δ : K) :
    read 5 1 z α F (y K-along (liftRoot z α F w δ)) =
      x K^5*(y K-C w-C δ*x K) := by
  rw [liftRoot,map_add,← sub_sub, map_sub,read_center]
  simp [read,test]; ring

@[simp] theorem centerPoly_zero (z α : K) (F : Polynomial K) :
    (centerPoly z α F).eval 0 = z := by simp [centerPoly]

@[simp] theorem liftRoot_zero (z α w δ : K) (F : Polynomial K) :
    (liftRoot z α F w δ).eval 0 = z := by simp [liftRoot]

theorem read_border (ha : 0 < a) (hb : 0 < b) (z α : K) (F : Polynomial K) (G : Plane K) :
    border (read a b z α F G) = Polynomial.C ((border G).eval z) :=
  border_test ha hb _ _ _ _

theorem Fit.left (h : Fit G (liftRoot 0 α F z δ) R E) (hr : R.eval 0 = -1) :
    ∃ W, read 5 1 0 α F G = x K^5*W ∧ Adapted W z δ 1 0 := by
  obtain ⟨B,hB⟩ := h.form
  obtain ⟨T,hT⟩ := h.error
  let A := read 5 1 0 α F (y K-along R+along E)
  let W := read 5 1 0 α F B
  refine ⟨(y K-C z-C δ*x K)*A+x K^2*W,?_,A,W,?_,by simp⟩
  · rw [hB,map_add,map_mul,read_liftRoot,map_mul,map_pow,show read 5 1 0 α F (x K) = x K by simp [read,test]]
    change x K^5*(y K-C z-C δ*x K)*A+x K^7*W = _
    ring
  · unfold A
    rw [read_border (by decide) (by decide)]
    simp [border_along,hr,hT]

theorem Fit.right_early (h : Fit G L R E) (hl : L.eval 0 = 0)
    (ha : 0 < a) (hb : 0 < b) (hn : n ≤ 6) {p : Polynomial K}
    (he : E = Polynomial.X^n*p)
    (hr : x K^(b*n+1) ∣ read a b (-1) β S (y K-along R)) :
    ∃ W, read a b (-1) β S G = x K^(b*n)*W ∧ border W = Polynomial.C (-(p.eval 0)) := by
  obtain ⟨B,hB⟩ := h.form
  obtain ⟨T,hT⟩ := hr
  let f := read a b (-1) β S
  let A := f (y K-along L)
  let H := f B
  have hj : b*7 = b*n+(b*(7-n)) := by rw [← mul_add,Nat.add_sub_of_le (by omega)]
  refine ⟨A*(x K*T+f (along p))+x K^(b*(7-n))*H,?_,?_⟩
  · rw [hB,he,map_add,map_mul,map_add,hT,map_mul,map_pow,along_X,map_mul,map_pow,map_mul,
      map_pow,show read a b (-1) β S (x K) = x K^b by simp [read,test],← pow_mul,← pow_mul,
      hj,pow_add _ (b*n) (b*(7-n)),pow_succ]
    change A*(x K^(b*n)*x K*T+x K^(b*n)*f (along p)) + x K^(b*n)*x K^(b*(7-n))*H = _
    ring
  · have ht := Nat.mul_pos hb (show 0 < 7-n by omega)
    unfold A f
    simp only [map_add,map_mul,map_pow,border_x,zero_pow ht.ne',zero_mul,zero_add,add_zero]
    rw [read_border ha hb,read_border ha hb]
    simp [border_along,hl]

theorem step {p : Polynomial K} (hp : E = Polynomial.X^n*p) (hz : p.eval 0 = 0) :
    Polynomial.X^(n+1) ∣ E := by
  rw [hp,pow_succ]
  exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero,hz]))

theorem Fit.right_five (h : Fit G L (liftRoot (-1) β S w ε) E) (hl : L.eval 0 = 0)
    {p : Polynomial K} (he : E = Polynomial.X^5*p) :
    ∃ W, read 5 1 (-1) β S G = x K^5*W ∧ (border W).eval w = -p.eval 0 := by
  obtain ⟨B,hB⟩ := h.form
  let f := read 5 1 (-1) β S
  let A := f (y K-along L)
  refine ⟨A*(y K-C w-C ε*x K+f (along p))+x K^2*f B,?_,?_⟩
  · have hx : f (x K) = x K := by simp [f,test]
    rw [hB,he,map_add,map_mul,map_add,read_liftRoot,map_mul,map_pow,along_X,map_mul,
      map_pow,map_mul,map_pow,show read 5 1 (-1) β S (x K) = x K from hx]
    unfold A f
    ring
  · unfold A f
    rw [map_add,map_mul,read_border (by decide) (by decide),map_add,read_border (by decide) (by decide)]
    simp [border_along,hl]

theorem Fit.right_six (h : Fit G L (liftRoot (-1) β S w ε) E) (hl : L.eval 0 = 0)
    (he : Polynomial.X^6 ∣ E) :
    ∃ W t, read 5 1 (-1) β S G = x K^5*W ∧ Adapted W w ε (-1) t := by
  obtain ⟨B,hB⟩ := h.form
  obtain ⟨p,hp⟩ := he
  obtain ⟨q,hq⟩ : Polynomial.X ∣ p-Polynomial.C (p.eval 0) := by
    exact Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])
  have hp' : E = Polynomial.X^6*(Polynomial.C (p.eval 0)+Polynomial.X*q) := by
    rw [hp,← hq,add_sub_cancel]
  let f := read 5 1 (-1) β S
  let A := f (y K-along L)
  let D := f B+A*f (along q)
  let W := (y K-C w-C ε*x K+C (p.eval 0)*x K)*A+x K^2*D
  refine ⟨W,p.eval 0,?_,A,D,?_,rfl⟩
  · rw [hB,hp',map_add,map_mul,map_add,read_liftRoot]
    simp only [map_mul,map_pow,map_add,along_C,along_X,
      show read 5 1 (-1) β S (x K) = x K by simp [read,test],
      show read 5 1 (-1) β S (C (p.eval 0)) = C (p.eval 0) by simp [read,test]]
    unfold W D A f
    ring
  · unfold A f
    rw [read_border (by decide) (by decide)]
    simp [border_along,hl]

theorem Fit.quarter (h : Fit G L (centerPoly (-1) β S) E) (hl : L.eval 0 = 0)
    (he : Polynomial.X^6 ∣ E) :
    ∃ W, read 23 4 (-1) β S G = x K^23*W ∧ border W = -Polynomial.X := by
  obtain ⟨B,hB⟩ := h.form
  obtain ⟨p,hp⟩ := he
  let f := read 23 4 (-1) β S
  let A := f (y K-along L)
  refine ⟨A*(y K+x K*f (along p))+x K^5*f B,?_,?_⟩
  · rw [hB,hp,map_add,map_mul,map_add,read_center]
    simp only [map_mul,map_pow,along_X,show read 23 4 (-1) β S (x K) = x K^4 by simp [read,test]]
    unfold A f
    ring
  · unfold A f
    rw [map_add,map_mul,read_border (by decide) (by decide)]
    simp [border_along,hl]

end J2.TwoForty.Twins
