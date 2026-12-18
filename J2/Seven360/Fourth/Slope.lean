module

public import J2.Seven360.Fourth.Sharp
public import J2.Poles.OuterFacePole
public import J2.Univariate.Gaps

/-! # The exterior slope at a surviving first moment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open MomentOrder
omit [IsAlgClosed K] in
theorem half_stride {a b t : ℤ} (hz : z ≠ 0)
    (hd : (faceCol (dir a b) t P).natDegree = 48)
    (he : (faceCol (dir a b) t P).rootMultiplicity z = 24) : a ∣ 2*b := by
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


omit [IsAlgClosed K] [CharZero K] in
theorem half_slope {a b : ℤ} (ha : 0 < a) (hl : a < b) (hu : b < a*4)
    (hg : a ∣ 2*b) (hk : 0 < k) (hkm : k ≤ 24)
    (h : 48*b-a*48 ∣ (a*4-b)*(k:ℤ)) : b = a*2 := by
  obtain ⟨j,hj⟩ := hg
  have h₀ : 2 < j := lt_of_mul_lt_mul_left (by omega : a*2 < a*j) ha.le
  have h₁ : j < 8 := lt_of_mul_lt_mul_left (by omega : a*j < a*8) ha.le
  obtain ⟨n,hn⟩ := h
  have he : (8-j)*(k:ℤ) = 48*(j-2)*n := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination 2*hn + ((k:ℤ)+48*n)*hj
  interval_cases j <;> norm_num at he <;> omega

structure Ridge (P : Plane K) (a b : ℤ) : Prop where
  ha : 0 < a
  hl : a < b
  top : Top (dir a b) P (48*b)
  degree : (faceCol (dir a b) (48*b) P).natDegree = 48
  split : ∀ z : K, (faceCol (dir a b) (48*b) P).rootMultiplicity z ≠ 48

theorem Ridge.slope {a b : ℤ} (t : Ridge P a b)
    (h : Fraction P (y K^1*Q) 48 1 R) (hb : Below P Q 48 1)
    (hp : MonicY P 48) (hr : (slice R 47).coeff 26 ≠ 0)
    (hj : Face 2 3 24 4 24 P Q f J) :
    b = a*2 ∧ ∃ z : K, z ≠ 0 ∧ (faceCol (dir a b) (48*b) P).rootMultiplicity z = 24 := by
  have ⟨ha,hl,hw,hd,hn⟩ := t
  obtain ⟨v,hv,hv'⟩ := half_direction h hb hp.bound ha hl hw.bound
    (by rw [hp.top,coeff_one_zero];exact one_ne_zero) (by simpa using hr)
    hj.source hd hn
  obtain ⟨hu,w,hw',hdv⟩ := outer_face_pole_of_bound hj.equation hj.jn
    (by decide : (2+3)*24-4+4 = 2*24+3*24) (w := dir a b) ha (by simp; omega)
    (by rw [hd]; norm_num; omega) hw (by omega) (by rwa [hd])
  have hk : (faceCol (dir a b) (48*b) P).rootMultiplicity w ≤ 24 := by
    by_cases he : w = v
    · rw [he,hv']
    have := Cover.two_orders (hw.faceCol_ne ha.ne') he
    omega
  exact ⟨half_slope ha hl hu (half_stride hv hd hv') hw' hk hdv,v,hv,hv'⟩

theorem Ridge.kill {a b : ℤ} (t : Ridge P a b) (h : Fraction P Q 48 1 R)
    (hp : MonicY P 48) (hj : Source P Q 48 72 4) (hi : 25 ≤ i) :
    (slice R 47).coeff i = 0 := by
  by_contra hr
  have ⟨ha,hl,hw,_,hn⟩ := t
  have h₀ : Fraction P (y K^0*Q) 48 1 R := by simpa using h
  obtain ⟨z,k,q,hk,hkm,ho,hq,_,he⟩ := signed_place h₀ Below.start hp.bound (by decide)
    ha.ne' hw.bound (along_direction 1 ha) (j := 0) (by norm_num)
    (by rw [hp.top,coeff_one_zero];exact one_ne_zero) hr hj (by decide) (by omega) (by omega)
  have h₁ := hn z
  rw [show q = 0 by omega] at he
  norm_num at he
  have h₂ := mul_le_mul_of_nonneg_right (show (25:ℤ) ≤ i by omega) ha.le
  have h₃ := mul_le_mul_of_nonneg_right (show (k:ℤ) ≤ 47 by omega) (sub_nonneg.mpr hl.le)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg k)
  apply hl.not_ge
  linear_combination he+h₃+h₄

end Fourth

end J2.Seven360
