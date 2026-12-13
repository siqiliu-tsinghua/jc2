module

public import J2.Local.Border
public import J2.Crossing.Branch

/-! # From a crossing to a local pair with one prescribed monomial source -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K}
  {g r s M B u v D c k n : ℕ} {z : K}

/-- Parameters of the local calculation. We require a positive excess ck-D.
The cleared pair has exactly the same coprime exponents as the original. -/
structure Chart (P Q : Plane K) (r s D c k : ℕ) : Prop where
  left : 1 < r
  right : r < s
  coprime : Nat.Coprime r s
  dp : 0 < D
  heavy : D < c*k
  bound : c ≤ (r+s)*D
  first : Starts P (r*k)
  second : Starts Q (s*k)
  equation : ∃ J : K, J ≠ 0 ∧ localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) P Q =
    C J * x K^((r+s)*D-c)

theorem Chart.rp (h : Chart P Q r s D c k) : 0 < r := Nat.zero_lt_of_lt h.left
theorem Chart.sp (h : Chart P Q r s D c k) : 0 < s := h.rp.trans h.right
theorem Chart.kp (h : Chart P Q r s D c k) : 0 < k :=
  Nat.pos_of_ne_zero fun he => by have := h.heavy; simp [he] at this
theorem Chart.cp (h : Chart P Q r s D c k) : 0 < c :=
  Nat.pos_of_ne_zero fun he => by have := h.heavy; simp [he] at this

theorem Chart.shift (h : Chart P Q r s D c k) {V : Plane K}
    (hb : border V = Polynomial.X) (hv : pderiv 1 V = 1) :
    Chart (subst (x K) V P) (subst (x K) V Q) r s D c k := by
  obtain ⟨J,hn,hj⟩ := h.equation
  refine ⟨h.left,h.right,h.coprime,h.dp,h.heavy,h.bound,h.first.shift hb,h.second.shift hb,
    J,hn,?_⟩
  rw [localJac_subst_y,hj,map_mul,subst_C,map_pow,subst_x,hv,mul_one]

theorem Chart.jac_ne (h : Chart P Q r s D c k) :
    localJac (↑(r*D : ℕ)) (↑(s*D : ℕ)) P Q ≠ 0 := by
  obtain ⟨J,hn,hj⟩ := h.equation
  rw [hj]
  exact mul_ne_zero ((map_ne_zero_iff C (C_injective _ _)).mpr hn) (pow_ne_zero _ (X_ne_zero _))

/-- Reindex along one face and then move the chosen root to zero. -/
def centerFace (w : Weight) (R : ℤ) (i : Fin 2) (z : K) (P : Plane K) : Plane K :=
  subst (x K) (y K+C z) (reindex w R i P)

theorem centerFace_source {w : Weight} {i : Fin 2} {R S E F : ℤ} {J : K}
    (h : localJac E F (reindex w R i P) (reindex w S i Q) = C J * x K ^ n)
    (z : K) :
    localJac E F (centerFace w R i z P) (centerFace w S i z Q) = C J * x K ^ n := by
  rw [centerFace,centerFace,localJac_subst_y,h,map_mul,subst_C,map_pow,subst_x]
  simp [y]

theorem Branch.chart [CharZero K] (h : Branch P Q H z g r s M B u v D c k) :
    Chart (centerFace (mixed u v) (↑(r*D : ℕ)) 0 z P)
      (centerFace (mixed u v) (↑(s*D : ℕ)) 0 z Q) r s D c k := by
  obtain ⟨α,β,hα,hβ,he,hf⟩ := h.powers
  have hu : 0 < u := h.edge.up
  have hw : mixed u v 1 ≠ 0 := by rw [mixed_one]; omega
  have hn := profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1) hw h.base_ne
  have hz : (profile 0 H).rootMultiplicity z = k := h.order
  have hb : c ≤ (r+s)*D := by
    have hc := h.edge.sum
    have hd := h.edge.lower
    have hle := Nat.le_mul_of_pos_left D (Nat.add_pos_left h.degrees.left_pos s)
    omega
  refine ⟨h.degrees.one_lt,h.degrees.lt,h.degrees.coprime,h.edge.dp,h.edge.heavy,hb,
    starts_reindex h.leading_left.bound hα he hn hz,
    starts_reindex h.leading_right.bound hβ hf hn hz,?_⟩
  obtain ⟨d,h₀,hj⟩ := h.minimal.keller
  have h₁ := initial_source h.leading_left.bound h.leading_right.bound hj
  have heq : (↑(r*D : ℕ) + ↑(s*D : ℕ) - ((u:ℤ) - v)).toNat = (r+s)*D-c := by
    rw [Nat.add_mul,h.edge.sum]
    have := h.edge.slope
    omega
  rw [heq] at h₁
  exact ⟨_,mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.crossing.up.ne')) h₀,
    centerFace_source h₁ z⟩

end J2
