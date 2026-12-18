module

public import J2.Poles.Face
public import J2.Path.SingleOrbit
public import J2.Residue.Select

/-! # Local values at one distinguished root with a uniform bound on the other orders -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q P' Q' H B R : Plane K} {z J : K} {f : K[X]}
  {r s D c m k l n N i j g M u : ℕ}

structure Isolated (r s D c m k l : ℕ) (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face r s D c m P Q f J where
  root : f.rootMultiplicity 0 = k
  light : ∀ x, x ≠ 0 → f.rootMultiplicity x ≤ l

variable [CharZero K] [IsAlgClosed K]

theorem isolated (h : Branch P Q H z g r s M m u 1 D c k)
    (hd : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M m u 1 D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ l ∨ i = k)) = true)
    (ht : Face r s D c m P' Q' ((GD.unitLeading (col H)).comp (X+C (z^u))) J) :
    Isolated r s D c m k l P' Q' ((GD.unitLeading (col H)).comp (X+C (z^u))) J := by
  obtain ⟨hz,hl⟩ := h.single_orbit hd hc
  have ho (x : K) : ((GD.unitLeading (col H)).comp (X+C (z^u))).rootMultiplicity x =
      (GD.unitLeading (col H)).rootMultiplicity (x+z^u) := by
    rw [order_comp (GD.unit_monic h.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C]
  refine ⟨ht,by rw [ho,zero_add,hz],?_⟩
  intro x hx
  rw [ho]
  exact hl _ (by simpa using hx)

theorem Isolated.value (h : Isolated r s D c m k l P Q f J)
    (hr : Piece P (y K^j*Q) B R (r*m) N) (hb : border B = border P)
    (hk : 0 < r*k) (hm : r*k < r*m) (hi : i ≤ n) (ht : n+2*(r*D) < N)
    (hc : c*l ≤ D) (he : (↑(r*D:ℕ)+n-↑(s*D:ℕ):ℤ)*l < D) :
    Value P (y K^j*Q) (r*k) N i (entry R i (r*m-1)) := by
  have hz : (border B).rootMultiplicity 0 = r*k := by
    rw [hb,h.first,order_pow h.monic.ne_zero,h.root]
  have hh := hr.select_power hz hk hm (i := i) (by omega : i+2*(r*D) < N)
    (h.toFace.source.multiple _) (by
      intro x hx _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have hu := h.light x hx
      constructor
      · exact_mod_cast (show c*(r*f.rootMultiplicity x) ≤ r*D by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hu).trans hc))
      have hb' : (↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ)*f.rootMultiplicity x < D := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (by omega : (↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ) ≤ ↑(r*D:ℕ)+n-↑(s*D:ℕ)) (Int.natCast_nonneg _))
        rcases le_total (↑(r*D:ℕ)+n-↑(s*D:ℕ):ℤ) 0 with hh|hh
        · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hh (Int.natCast_nonneg _))
            (by exact_mod_cast h.dp)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hh) he
      rw [Nat.cast_mul r (f.rootMultiplicity x),mul_left_comm,Nat.cast_mul r D]
      exact mul_lt_mul_of_pos_left hb' (by exact_mod_cast Nat.zero_lt_of_lt h.left))
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh

end J2.Poles
