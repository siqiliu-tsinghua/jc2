module

public import J2.ThreeEightyFour.AtlasReverseRows
public import J2.ThreeEightyFour.AtlasFlipBands

/-! # Seven prescribed faces in ordinary coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

structure Cap (ω : Weight) (P : Plane K) (A : ℤ) (Q : Plane K) : Prop where
  bound : Bound ω P A
  head : face ω A P = Q

def pencil (z : K) := y K+C z*x K

structure Faces (F Y V D : Plane K) (z v d e κ l t : K) : Prop where
  f : Cap (dir 1 1) F 4 (C (κ^2)*(y K^2*pencil z^2))
  g : Cap (dir 1 1) Y 4 (C l*(y K^3*pencil z))
  h : Cap (dir 1 1) V 4 (C ((l/κ)^2)*y K^4)
  det : Cap (dir 1 1) D 5 (C (e/3)*(y K*pencil z^2*pencil (z-v)^2))
  f₂ : Cap (axis 0) F 2 (C (κ^2*z^2)*(x K^2*(y K*(y K-C d))))
  g₂ : Cap (axis 0) Y 2 (C t*(x K^2*(y K-C d)))
  h₂ : Cap (axis 0) V 2 (C (t^2/(κ^2*z^2))*x K^2)

theorem pencil_total (z : K) : IsWeightedHomogeneous (dir 1 1) (pencil z) 1 :=
  (isWeightedHomogeneous_X K _ 1).add ((isWeightedHomogeneous_X K _ 0).C_mul _)

variable [CharZero K] [IsAlgClosed K]

theorem Bend.faces (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) (ht : (band hor (-2) Y).coeff 2 = 0) :
    ∃ l t : K, l ≠ 0 ∧ t ≠ 0 ∧ -d*t^2 = e/3*z^2*(z-v)^2 ∧
      Faces (flip 4 F) (flip 4 Y) (flip 4 V) (flip 5 D) z v d e κ l t := by
  obtain ⟨l,hl,hy,hv⟩ := u.forms h ht
  obtain ⟨t,hn,hy',he,hv'⟩ := u.rows h ht
  have ha : IsWeightedHomogeneous (dir 1 1) (y K) 1 := isWeightedHomogeneous_X K _ 1
  have hx : IsWeightedHomogeneous (axis 0) (x K) 1 := isWeightedHomogeneous_X K _ 0
  have hb : IsWeightedHomogeneous (axis 0) (y K) 0 := isWeightedHomogeneous_X K _ 1
  have hc := hb.sub (isWeightedHomogeneous_C (axis 0) d)
  refine ⟨l,t,hl,hn,he,⟨⟨flip_bound h.f_size,?_⟩,⟨flip_bound (u.y_size h),?_⟩,
    ⟨flip_bound (u.v_size h),?_⟩,⟨flip_bound h.data.d_size,?_⟩,
    ⟨flip_axis_bound h.f_size h.f_order (by decide),?_⟩,
    ⟨flip_axis_bound (u.y_size h) (u.y_order h) (by decide),?_⟩,
    ⟨flip_axis_bound (u.v_size h) (u.v_order h) (by decide),?_⟩⟩⟩
  · refine match_band (by decide) (((ha.pow 2).mul ((pencil_total z).pow 2)).C_mul _) ?_
    rw [flip_total h.f_size,u.head.quartic]
    simp [pencil,basePair,mul_pow]
  · refine match_band (by decide) (((ha.pow 3).mul (pencil_total z)).C_mul _) ?_
    rw [flip_total (u.y_size h),hy]
    simp [pencil]
  · refine match_band (by decide) ((ha.pow 4).C_mul _) ?_
    rw [flip_total (u.v_size h),hv]
    simp
  · refine match_band (by decide)
      (((ha.mul ((pencil_total z).pow 2)).mul ((pencil_total (z-v)).pow 2)).C_mul _) ?_
    rw [flip_total h.data.d_size,h.d_head]
    simp [pencil,mul_assoc]
  · refine match_band (by decide) (((hx.pow 2).mul (hb.mul hc)).C_mul _) ?_
    rw [flip_axis h.f_size h.f_order (by decide),h.f_row u.head]
    simp [rayPair]
  · refine match_band (by decide) (((hx.pow 2).mul hc).C_mul _) ?_
    rw [flip_axis (u.y_size h) (u.y_order h) (by decide),hy']
    simp
  · refine match_band (by decide) ((hx.pow 2).C_mul _) ?_
    rw [flip_axis (u.v_size h) (u.v_order h) (by decide),hv']
    simp

end J2.ThreeEightyFour.Atlas
