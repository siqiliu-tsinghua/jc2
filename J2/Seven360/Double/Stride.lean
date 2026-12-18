module

public import J2.Seven360.Double.Direction
public import J2.Poles.OuterFacePole
public import J2.Univariate.Gaps

/-! # The required slope is incompatible with an integral exterior pole -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


theorem half_incompatible {a b : ℤ} (ha : 0 < a) (hl : 0 < a+b) (hu : b < a*3)
    (hg : a ∣ 2*b) (hk : 0 < k) (hkm : k ≤ 20)
    (h : 48*a+40*b-a*8 ∣ (a*3-b)*(k:ℤ)) : False := by
  obtain ⟨j,hj⟩ := hg
  have h₀ : -2 < j := lt_of_mul_lt_mul_left (by omega : a*(-2) < a*j) ha.le
  have h₁ : j < 6 := lt_of_mul_lt_mul_left (by omega : a*j < a*6) ha.le
  obtain ⟨n,hn⟩ := h
  have he : (6-j)*(k:ℤ) = 40*(2+j)*n := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination 2*hn + ((k:ℤ)+40*n)*hj
  interval_cases j <;> norm_num at he <;> omega

omit [IsAlgClosed K] in
theorem half_stride {a b t : ℤ} (hz : z ≠ 0)
    (hd : (faceCol (dir a b) t P).natDegree = 40)
    (he : (faceCol (dir a b) t P).rootMultiplicity z = 20) : a ∣ 2*b := by
  by_contra hn
  suffices h : Gaps 3 (faceCol (dir a b) t P) by
    have := h.order_bound hz
    omega
  intro i j hi hj hij
  obtain ⟨u,hu,hi'⟩ := profile_hit (i := 1) hi
  obtain ⟨v,hv,hj'⟩ := profile_hit (i := 1) hj
  have hu' := (mem_face_iff.mp hu).2
  have hv' := (mem_face_iff.mp hv).2
  rw [wt_dir,hi'] at hu'
  rw [wt_dir,hj'] at hv'
  by_contra! hlt
  apply hn
  rcases show (j:ℤ) = i+1 ∨ (j:ℤ) = i+2 by omega with hh|hh
  · rw [hh] at hv'
    refine ⟨2*((u 0:ℤ)-v 0),?_⟩
    linear_combination 2*hv'-2*hu'
  rw [hh] at hv'
  refine ⟨(u 0:ℤ)-v 0,?_⟩
  linear_combination hv'-hu'

theorem half_split {a b : ℤ} (h : Fraction P (y K^1*Q) 40 A R) (hb : Below P Q 40 1)
    (hp : Bound (axis 1) P 40) (ha : 0 < a) (hba : 0 < a+b)
    (hw : Top (dir a b) P (48*a+40*b)) (hn : (slice P 40).coeff 48 ≠ 0)
    (hr : (slice R 39).coeff (A.natDegree+50) ≠ 0) (hj : Face 2 3 4 3 20 P Q f J)
    (hd : (faceCol (dir a b) (48*a+40*b) P).natDegree = 40)
    (hn' : ∀ z, (faceCol (dir a b) (48*a+40*b) P).rootMultiplicity z ≠ 40) : False := by
  obtain ⟨v,hv,hv'⟩ := half_direction h hb hp ha hba hw.bound hn hr hj.source hd hn'
  obtain ⟨hu,w,hw',hdv⟩ := outer_face_pole_of_bound hj.equation hj.jn
    (by decide : (2+3)*4-3+3 = 2*4+3*4) (w := dir a b) ha (by simp; omega)
    (by rw [hd]; norm_num; omega) hw (by omega) (by rwa [hd])
  have hk : (faceCol (dir a b) (48*a+40*b) P).rootMultiplicity w ≤ 20 := by
    by_cases he : w = v
    · rw [he,hv']
    have := Cover.two_orders (hw.faceCol_ne ha.ne') he
    omega
  exact half_incompatible ha hba hu (half_stride hv hd hv') hw' hk hdv

end Double

end J2.Seven360
