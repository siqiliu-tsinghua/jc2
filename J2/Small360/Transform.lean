module

public import J2.Small360.Compare
public import J2.UnitGap.End

/-! # Actual translated coordinates at a first split -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J : K} {f L : K[X]}
    {a b d e k m n i v M B D c r s : ℕ}

theorem drift (h : Shifts r s c k (center z P) (center z Q) U V) :
    ∃ Y : Plane K, subst (x K) Y P = U ∧ subst (x K) Y Q = V ∧
      border Y = X+C z ∧ MvPolynomial.pderiv 1 Y = 1 := by
  induction h with
  | refl => exact ⟨y K+MvPolynomial.C z,rfl,rfl,by simp,by simp [y]⟩
  | @push _ _ _ a t _ w _ _ _ ih =>
    obtain ⟨Y,rfl,rfl,he,hy⟩ := ih
    refine ⟨subst (x K) (shiftY a t) Y,?_,?_,?_,?_⟩
    · rw [subst_subst,subst_x]
    · rw [subst_subst,subst_x]
    · rw [border_subst,he]
      simp [shiftY,w.ap.ne']
    rw [pderiv_subst,hy]
    simp [shiftY,x,y]

theorem split_power (s : Split U V H 2 3 k a b) :
    ∃ u : K, u ≠ 0 ∧ col (front U (2*k) a b) = C u*(col H)^2 := by
  obtain ⟨u,_,hu,_,he,_⟩ := s.powers
  exact ⟨u,hu,by rw [he,map_mul,col_C,map_pow]⟩

theorem order_square {u : K} (hu : u ≠ 0) (hf : f ≠ 0) (z : K) :
    (C u*f^2).rootMultiplicity z = 2*f.rootMultiplicity z := by
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ hf)),
      rootMultiplicity_C,zero_add,order_pow hf]

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] [CharZero K] in
theorem start_order (g : Starts (center z P) k) :
    (border P).rootMultiplicity z = k := by
  have hb : border P ≠ 0 := fun he => g.ne (by simp [border_center,he])
  have ho := g.ord
  rw [← row_order_zero,border_center,order_comp hb (by simp)] at ho
  simpa using ho

omit [IsAlgClosed K] [CharZero K] in
theorem split_ray (h : Chart (center z P) (center z Q) 2 3 D c k)
    (path : Shifts 2 3 c k (center z P) (center z Q) U V)
    (g : Chart U V 2 3 D c k)
    (w : Tie U V 2 3 k a b) (u : Cut 2 3 D c k a b d e)
    (s : Split U V H 2 3 k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    ∃ t : Ray P (↑(2*D:ℕ)) c (border P), t.z = z ∧ t.a = a ∧ t.b = b ∧
      t.A = (↑(2*d:ℕ)) ∧ t.d = e ∧ t.p = col (front U (2*k) a b) := by
  obtain ⟨Y,hY,_,hb,hy⟩ := drift path
  obtain ⟨x,hx,hs⟩ := split_power s
  have hd : (col (front U (2*k) a b)).natDegree = 2*k := by
    rw [hs,natDegree_C_mul hx,natDegree_pow,s.degree w.bp,mul_comm]
  have hp := h.dp
  have hq := h.kp
  have hu := u.weight
  have hv := u.source
  have ha := u.ap
  have hw := w.bp
  refine ⟨⟨z,Y,hb,hy,a,b,↑(2*d:ℕ),e,_,by omega,by omega,by have := u.dp; omega,by omega,
    ?_,?_,?_,?_,?_,?_,?_,by have := u.ep; omega⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [hY]
    exact u.layer g.first w.first
  · rw [hd]
    push_cast
    have hu' := congrArg (Nat.cast : ℕ → ℤ) hu
    push_cast at hu'
    linear_combination 2*hu'
  · omega
  · exact (start_order h.first).trans hd.symm
  · intro t
    rw [hd,hs,order_square hx (s.col_ne w.bp)]
    have := hm t
    omega
  · omega
  · have hh := h.heavy
    have hg : 2*d*c < 2*D*e := by
      have he' := Nat.mul_lt_mul_of_pos_left hh ha
      have hd' := congrArg (· * c) hu
      have hc' := congrArg (D * ·) hv
      nlinarith only [he',hd',hc']
    exact_mod_cast hg

end J2.Small360
