module

public import J2.Split360.Rows
public import J2.Poles.Three

/-! # Normalization of the degree-45 horizontal chart -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

def pair (b : K) := X*(X-C b)

def shape (b e : K) := (X-C e)*pair b^7

def topY (d : ℕ) (P : Plane K) := reindex (axis 1) d 0 P

omit [CharZero K] [IsAlgClosed K] in
theorem topRow (hp : Bound (axis 1) P d) (he : i+j = d) :
    coeffX (topY d P) i = slice P j := by
  ext a
  rw [slice_coeff,coeffX_coeff]
  exact CommonRow.axis_entry hp he a

omit [CharZero K] [IsAlgClosed K] in
theorem normalize (hf : f ≠ 0)
    (hh : ∃ p : K, p ≠ 0 ∧ border P = C p*f^r) :
    ∃ u : K, u ≠ 0 ∧ border (MvPolynomial.C u*P) = (GD.unitLeading f)^r := by
  obtain ⟨p,hp,hp'⟩ := hh
  refine ⟨f.leadingCoeff⁻¹^r*p⁻¹,mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))) (inv_ne_zero hp),?_⟩
  rw [map_mul,border_C,hp',← mul_assoc,← map_mul,mul_assoc,inv_mul_cancel₀ hp,mul_one,
    GD.unitLeading,mul_pow,map_pow,mul_comm]

structure Board (P Q T : Plane K) (b e u v J : K) : Prop where
  horizontal : Horizontal P Q T 3 4 75 15
  centered : Centered P Q 3 4 75 15 35
  left : b ≠ 0
  right : e ≠ 0
  distinct : e ≠ b
  second : (row T).rootMultiplicity b = 35
  simple : (row T).rootMultiplicity e = 5
  mother : GD.unitLeading (row T) = shape b e^5
  firstUnit : u ≠ 0
  secondUnit : v ≠ 0
  chart : Face 3 4 15 1 75 (topY 45 (MvPolynomial.C u*P))
    (topY 60 (MvPolynomial.C v*Q)) (shape b e^5) J

theorem board (h : Horizontal P Q T 3 4 75 15) (hc : Centered P Q 3 4 75 15 35) :
    ∃ b e u v J, Board P Q T b e u v J := by
  obtain ⟨b,e,hb,he,heb,ho,hl⟩ := roots15 h hc
  have hz := h.order_zero hc
  have hu : GD.unitLeading (row T) = shape b e^5 := by
    rw [three_exact (GD.unit_monic h.ne) (by rw [GD.unit_degree h.ne,h.degree])
      hb he heb.symm ((GD.unit_order h.ne 0).trans hz)
      ((GD.unit_order h.ne b).trans ho) ((GD.unit_order h.ne e).trans hl)]
    rw [shape,pair,mul_pow,← pow_mul,mul_pow,mul_comm ((X-C e)^5)]
  have col := CommonRow.horizontal h one_ne_zero one_ne_zero
    (z := 0) (by rw [hz];decide) (by rw [hz];decide)
  rw [map_one,one_mul,one_mul] at col
  obtain ⟨u,hu₁,hp⟩ := normalize h.ne col.first
  obtain ⟨v,hv₁,hq⟩ := normalize h.ne col.second
  obtain ⟨J,hJ,hj⟩ := (CommonRow.horizontal h hu₁ hv₁
    (z := 0) (by rw [hz];decide) (by rw [hz];decide)).source
  obtain ⟨S,hS⟩ := h.clock
  refine ⟨b,e,u,v,J,h,hc,hb,he,heb,ho,hl,hu,hu₁,hv₁,?_⟩
  rw [← hu,topY,topY,reindex_C_mul,reindex_C_mul]
  exact ⟨by decide,by decide,by decide,by decide,by decide,GD.unit_monic h.ne,
    (GD.unit_degree h.ne).trans h.degree,⟨_,GD.unit_clock hS⟩,hp,hq,hJ,hj⟩

end J2.Split360
