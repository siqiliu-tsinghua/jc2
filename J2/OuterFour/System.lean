module

public import J2.OuterFour.Envelope
public import J2.Variation.Initial
public import J2.Good.Specialize

/-! # A common scaling for the primitive equations and the two physical bounds -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

/-- Necessary conditions on the four rows, with the centre and the
individual terminal charts still to be specified. -/
structure System (f u v h : K[X]) (t : K) : Prop where
  du : u.natDegree ≤ 7
  dv : v.natDegree ≤ 15
  first : ∃ N, One f u N ∧ N.natDegree ≤ 8
  second : ∃ M, Two f u v M ∧ M.natDegree ≤ 24
  quad : (Physical.dispersion t f u v).natDegree ≤ 8
  cube : (Physical.tail t f u h).natDegree ≤ 10

theorem Envelope.system (e : Envelope U f u v h t) : System f u v h t :=
  ⟨e.du,e.dv,e.first_eq,e.second_eq,e.quadratic,e.cubic⟩

def scale (s d : K) (f : K[X]) := C s*Good.dilate (d^2) f

theorem scale_degree (s d : K) (f : K[X]) : (scale s d f).natDegree ≤ f.natDegree :=
  (natDegree_C_mul_le ..).trans (dilate_degree ..)

theorem One.scale_eq (e : One f u N) (s l d : K) :
    One (scale s d f) (scale (s*l*d^4) d u) (scale (s*l*d^2) d N) := by
  unfold One at *
  have ht := congrArg (Good.dilate (d^2)) e
  simp only [scale,derivative_C_mul,derivative_dilate]
  simp only [map_sub,map_mul,map_pow,map_ofNat] at ht ⊢
  linear_combination C s^2*C l*C d^4*ht

theorem Two.scale_eq (e : Two f u v M) (s l d : K) :
    Two (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
      (scale (s^2*l^2*d^6) d M) := by
  unfold Two at *
  have ht := congrArg (Good.dilate (d^2)) e
  simp only [scale,derivative_C_mul,derivative_dilate]
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,Good.dilate_X] at ht ⊢
  linear_combination C s^3*C l^2*C d^6*ht

theorem System.rescale (e : System f u v h t) (s l d : K) :
    System (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
      (scale (s^3*l^3*d^10) d h) (l*d^2*t) := by
  obtain ⟨N,hn,hn'⟩ := e.first
  obtain ⟨M,hm,hm'⟩ := e.second
  refine ⟨(scale_degree ..).trans e.du,(scale_degree ..).trans e.dv,
    ⟨_,hn.scale_eq s l d,(scale_degree ..).trans hn'⟩,⟨_,hm.scale_eq s l d,
      (scale_degree ..).trans hm'⟩,?_,?_⟩
  · have he : Physical.dispersion (l*d^2*t) (scale s d f) (scale (s*l*d^4) d u)
        (scale (s^2*l^2*d^6) d v) = scale (s^2*l^2*d^4) d (Physical.dispersion t f u v) := by
      simp only [Physical.dispersion,scale,map_sub,map_add,map_mul,map_pow,map_ofNat,Good.dilate_X,
        Good.dilate_C,derivative_C_mul,derivative_dilate]
      ring
    rw [he]
    exact (scale_degree ..).trans e.quad
  have he : Physical.tail (l*d^2*t) (scale s d f) (scale (s*l*d^4) d u)
      (scale (s^3*l^3*d^10) d h) = scale (s^3*l^3*d^10) d (Physical.tail t f u h) := by
    simp only [Physical.tail,scale,derivative_C_mul,derivative_dilate]
    simp only [map_add,map_mul,map_pow,Good.dilate_C]
    ring
  rw [he]
  exact (scale_degree ..).trans e.cube

end J2.OuterFour
