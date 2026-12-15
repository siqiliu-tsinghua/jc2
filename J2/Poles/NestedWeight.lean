module

public import J2.Poles.Nested
public import J2.Residue.ReadZoom
public import J2.Residue.ScaleZero

/-! # Transporting centered powers across a first integral split -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue Cluster

variable {K : Type*} [Field K] {P Q : Plane K}
    {k l d i j M N : ℕ} {A : Plane K → Plane K → Prop}

/-- Test a centered power on an integral child by letting the parent weight
follow the linear part of the chosen path. -/
theorem Nested.moment (h : Nested P Q k l A)
    (ha : ∀ {U V : Plane K}, A U V → AtIndex U (y K^d*V) k M j 0 → False)
    (hp : ∀ z : K, Value P ((y K-C z*x K)^d*Q) k N i 0)
    (hk : 0 < k) (hj : j+(d+l) = i+(k-1)) (ht : k+(d+l+M) ≤ N) : False := by
  obtain ⟨a,b,z,hn,hh⟩ := h.realize
  have he : zoom 1 1 Q = x K^l*focus 1 1 l Q := by
    simpa only [focus,Nat.cast_one,one_mul] using
      (zoom_eq (a := 1) (b := 1) (m := l) (P := Q) (by simpa using h.right))
  have hv : zoom 1 1 ((y K-C z*x K)^d*Q) = x K^(d+l)*((y K-C z)^d*focus 1 1 l Q) := by
    rw [map_mul,he,map_pow,map_sub,map_mul,show zoom 1 1 (y K) = x K^1*y K from subst_y _ _,
      show zoom 1 1 (C z) = C z from subst_C _ _ _,show zoom 1 1 (x K) = x K^1 from subst_x _ _,
      pow_one,show x K*y K-C z*x K = x K*(y K-C z) by ring,mul_pow,pow_add,mul_mul_mul_comm]
  obtain ⟨B,R,hB,hR⟩ := (hp z).zoom_to hk (by decide : 0 < 1)
    (by decide : 0 < 1) (by simpa using h.left) hv (j := j) (M := M) (by simpa) (by simpa)
  have hc : AtIndex (center z (focus 1 1 k P)) (y K^d*center z (focus 1 1 l Q)) k M j 0 := by
    have hw := hB.shift z
    rw [map_mul,map_pow,map_sub,show center z (y K) = y K+C z from subst_y _ _,
      show center z (C z) = C z from subst_C _ _ _,add_sub_cancel_right] at hw
    exact ⟨_,_,hw,(shift_entry hB.low hk z _).trans hR⟩
  apply ha hh
  rw [child,child,mul_left_comm (y K^d)]
  exact hc.scale_zero hn b

end J2.Poles
