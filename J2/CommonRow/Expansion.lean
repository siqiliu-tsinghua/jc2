module

public import J2.CommonRow.Law
public import J2.Cluster.Focus

/-! # Simultaneous polynomial corrections on all translated and ramified charts -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ}

/-- Polynomial differences with any finite list of lower weight corrections.
The same constants are used at every centre and depth. -/
inductive Expansion (r s : ℕ) : (ℕ → Plane K → Plane K → Plane K) → Prop
  | base : Expansion r s (fun _ P Q => Q^r-P^s)
  | sub {F : ℕ → Plane K → Plane K → Plane K} {u v k : ℕ} : Expansion r s F → 0 < k → k+u*r+v*s = r*s → (α : K) →
      Expansion r s (fun D P Q => F D P Q - MvPolynomial.C α*(x K^(k*D)*(P^u*Q^v)))

namespace Expansion

theorem move (h : Expansion r s F) (P Q W : Plane K) (D : ℕ) :
    F D (subst (x K) W P) (subst (x K) W Q) = subst (x K) W (F D P Q) := by
  induction h with
  | base => simp
  | sub _ _ _ _ ih => simp [ih]

theorem center (h : Expansion r s F) (e : First (F D P Q) i g) (z : K) :
    First (F D (Residue.center z P) (Residue.center z Q)) i (g.comp (X+C z)) := by
  obtain ⟨W,hw,rfl⟩ := e.eq
  refine ⟨mt comp_X_add_C_eq_zero_iff.mp e.ne,Residue.center z W,?_,border_center _ _⟩
  rw [Residue.center,h.move,hw,map_mul,map_pow,subst_x]

theorem shifts (h : Expansion r s F) (e : First (F D P Q) i g)
    (path : Shifts r s c k P Q U V) : First (F D U V) i g := by
  induction path with
  | refl => exact e
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨W,hw,rfl⟩ := ih.eq
    refine ⟨ih.ne,subst (x K) (shiftY a z) W,?_,border_shear _ t.ap z⟩
    rw [h.move,hw,map_mul,map_pow,subst_x]

theorem zoom (h : Expansion r s F)
    (hd : b*D = m+d) (hp : Residue.zoom a b P = x K^(m*r)*U)
    (hq : Residue.zoom a b Q = x K^(m*s)*V) :
    Residue.zoom a b (F D P Q) = x K^(m*(r*s))*F d U V := by
  induction h with
  | base =>
    rw [map_sub,map_pow,map_pow,hp,hq,mul_pow,mul_pow,← pow_mul,← pow_mul,
      show m*s*r = m*(r*s) by ring,mul_assoc,mul_sub]
  | @sub F u v k _ _ hk α ih =>
    have he : b*(k*D)+m*r*u+m*s*v = m*(r*s)+k*d := by
      linear_combination k*hd+m*hk
    rw [map_sub,ih,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,hp,hq,
      show Residue.zoom a b (x K) = x K^b by simp [Residue.zoom],
      show Residue.zoom a b (MvPolynomial.C α) = MvPolynomial.C α by simp [Residue.zoom],
      mul_pow,mul_pow,← pow_mul,← pow_mul (x K),← pow_mul (x K)]
    have hx := congrArg (fun n => x K^n) he
    simp only [pow_add] at hx
    linear_combination -MvPolynomial.C α*U^u*V^v*hx

theorem focus (h : Expansion r s F) (hd : b*D = a*k+d)
    (hp : Bound (inward a b) P (-((a:ℤ)*↑(r*k:ℕ))))
    (hq : Bound (inward a b) Q (-((a:ℤ)*↑(s*k:ℕ)))) :
    Residue.zoom a b (F D P Q) = x K^(a*(r*s*k))*
      F d (Cluster.focus a b (r*k) P) (Cluster.focus a b (s*k) Q) := by
  rw [show a*(r*s*k) = a*k*(r*s) by ring]
  apply h.zoom hd
  · rw [show a*k*r = a*(r*k) by ring,Cluster.focus,← Nat.cast_mul]
    exact zoom_eq (by rwa [Nat.cast_mul])
  · rw [show a*k*s = a*(s*k) by ring,Cluster.focus,← Nat.cast_mul]
    exact zoom_eq (by rwa [Nat.cast_mul])

theorem border_zero (h : Expansion r s F) (hd : 0 < D)
    (hp : border P = f^r) (hq : border Q = f^s) : border (F D P Q) = 0 := by
  induction h with
  | base =>
    rw [map_sub,map_pow,map_pow,hp,hq,← pow_mul,← pow_mul,mul_comm,sub_self]
  | sub _ hk _ _ ih =>
    rw [map_sub,ih,map_mul,map_mul,map_pow,border_x,zero_pow (Nat.mul_pos hk hd).ne',
      zero_mul,mul_zero,sub_zero]

end Expansion

end J2.CommonRow
