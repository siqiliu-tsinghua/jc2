module

public import J2.FourHundred.FifteenThreeSextic

/-! # Reversing the sextic and decic and transporting the bracket -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- Exchange the axes and reverse the degree in the original second variable. -/
def back (n : ℤ) : Plane K →ₗ[K] Plane K := reindex (axis 1) n 0

theorem back_read (hp : Bound (axis 1) P ↑n) (hi : i+j = n) :
    coeffX (back ↑n P) i = slice P j := by
  ext t
  rw [coeffX_coeff,slice_coeff,entry,entry,P.as_sum,map_sum,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := hp _ hd
  rw [wt_axis] at ht
  rw [back,reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,
    wt_axis]
  congr 1
  apply propext
  rw [idx_eq_iff]
  constructor
  · intro e
    exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  · rintro rfl
    rw [idx_left,idx_right]
    omega

theorem back_limit (P : Plane K) (n : ℕ) :
    Bound (axis 0) (back ↑n P) ↑n := by
  intro d hd
  obtain ⟨s,_,rfl⟩ := reindex_hit hd
  rw [wt_axis,idx_left,wt_axis]
  omega

def xx (P : Plane K) := x K*MvPolynomial.pderiv 0 P
def yy (P : Plane K) := y K*MvPolynomial.pderiv 1 P
def drift (P : Plane K) := 2*yy P-xx P

def action (k : ℕ) (P Q : Plane K) :=
  3*P*drift Q-k*Q*drift P + yy P*xx Q-xx P*yy Q

theorem back_x (K : Type*) [Field K] : back (axis 1 0) (x K) = y K := by
  rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],
    back,reindex_term]
  simp [wt_idx,axis]

theorem back_radial {d : ℤ} (hp : Bound (axis 1) P d) (E : ℤ) :
    back d (radial E P) = (E:Plane K)*back d P-yy (back d P) := by
  rw [radial,map_sub,back,reindex_int_mul,yy,reindex_partial,
    ← show reindex (axis 1) (axis 1 0) 0 (x K) = y K from back_x K,
    ← (bound_x K _).reindex_mul (hp.partial 0),add_sub_cancel]

theorem back_yy {d : ℤ} (hp : Bound (axis 1) P d) :
    back d (yy P) = radial d (back d P) := by
  rw [back,hp.reindex_radial]
  simp [weightedEuler,axis,yy]

theorem back_action (hp : MonicY P 6) (hq : MonicY Q 10) :
    action 5 (back 6 P) (back 10 Q) = back 16 (y K*localJac 3 5 P Q) := by
  have he : y K*localJac 3 5 P Q = radial 3 P*yy Q-yy P*radial 5 Q := by
    unfold localJac yy
    ring
  have hy {R : Plane K} {d : ℤ} (h : Bound (axis 1) R d) : Bound (axis 1) (yy R) d :=
    ((bound_y _ _).mul (h.partial 1)).mono (by omega)
  have h₁ : Bound (axis 1) P 6 := hp.bound
  have h₂ : Bound (axis 1) Q 10 := hq.bound
  rw [he,map_sub,show (16:ℤ) = 6+10 by decide]
  change _ = reindex _ _ _ _ - reindex _ _ _ _
  rw [(h₁.radial _).reindex_mul (hy h₂),(hy h₁).reindex_mul (h₂.radial _)]
  change _ = back 6 _*back 10 _-back 6 _*back 10 _
  rw [back_radial h₁,back_radial h₂,back_yy h₁,back_yy h₂]
  unfold action drift radial xx
  push_cast
  ring

structure Mirror (P Q : Plane K) (J : K) : Prop where
  start : border P = 1
  flat : coeffX P 1 = 0
  first : (coeffX P 2).natDegree ≤ 1
  monic : border Q = 1
  bound : Bound (axis 0) Q 10
  high : ∀ i < 11, coeffX (action 5 P Q) i = 0
  eleven : coeffX (action 5 P Q) 11 = C J
  thirteen : (coeffX (action 5 P Q) 13).natDegree = 6
  nz : J ≠ 0

theorem System.mirror (h : System P Q J) : Mirror (back 6 P) (back 10 Q) J := by
  have hb := h.first.bound.localJac h.second.bound 3 5
  have hd : Bound (axis 1) (y K*localJac 3 5 P Q) ↑(16:ℕ) :=
    ((bound_y K _).mul hb).mono (by decide)
  have he (i j : ℕ) (hs : i+(j+1) = 16) :
      coeffX (action 5 (back 6 P) (back 10 Q)) i = slice (localJac 3 5 P Q) j := by
    rw [back_action h.first h.second]
    exact (back_read hd hs).trans (slice_y_mul _ _)
  refine ⟨?_,?_,?_,?_,back_limit _ 10,?_,(he 11 4 rfl).trans h.rhs.four,?_,h.nonzero⟩
  · exact (coeffX_zero _).symm.trans ((back_read h.first.bound (i:=0) (j:=6) rfl).trans
      h.first.top)
  · exact (back_read h.first.bound (i:=1) (j:=5) rfl).trans h.flat
  · rw [show coeffX (back 6 P) 2 = slice P 4 from back_read h.first.bound rfl]
    exact line_degree h.small (by decide)
  · exact (coeffX_zero _).symm.trans ((back_read h.second.bound (i:=0) (j:=10) rfl).trans
      h.second.top)
  · intro i hi
    rw [he i (15-i) (by omega),h.rhs.above _ (by omega)]
  · rw [he 13 2 rfl,h.rhs.two]

end J2.FourHundred.FifteenThree
