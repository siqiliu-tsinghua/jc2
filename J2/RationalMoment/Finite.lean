module

public import J2.RationalMoment.Direction
public import J2.RationalMoment.Segment
public import J2.Residue.Column
public import J2.Transfer.Branch

/-! # A single light horizontal point and the cost of an ordinate power -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R S U V G : Plane K} {A B : Polynomial K}
    {m j l E F u i N : ℕ}
    {z : K}

variable [CharZero K] [IsAlgClosed K]

/-- A numerator of Y-degree j costs at most floor(j/2) at a light
horizontal centre of slope at most one half. -/
theorem Fraction.half_cost (h : Fraction P (G*Q) m A R)
    (hp : Bound (axis 1) P m) (hj : Keller (translateX z P) (translateX z Q))
    (hg : Bound (axis 1) G j) (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hz : 2*(slice P m).rootMultiplicity z < m)
    (hw : Bound (dir (-2) 1) (translateX z P) ((m:ℤ)-2*(slice P m).rootMultiplicity z)) :
    A.rootMultiplicity z+(slice P m).rootMultiplicity z ≤
      (slice R (m-1)).rootMultiplicity z+j/2 := by
  have h' := h.translate z
  rw [map_mul] at h'
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hA : Bound (dir (-2) 1) (along (A.comp (X+C z))) (-2*A.rootMultiplicity z) := by
    intro i hi
    have h₁ := along_finite A z 0 i hi
    have h₂ := along_bound _ i hi
    rw [wt_axis] at h₂
    rw [wt_dir] at h₁ ⊢
    omega
  have hG : Bound (dir (-2) 1) (translateX z G) j := by
    intro i hi
    have h₁ := hg.translateX_y z i hi
    rw [wt_axis] at h₁
    rw [wt_dir]
    omega
  obtain ⟨t,k,w,hk,ht⟩ := h'.test_pole (hp.translateX_y z) (by omega) hw
    (by decide) (by ring) (coeff _ _ ha) hA (coeff _ _ hr) (jac_source hj)
    (by decide) (by omega) (by decide) hG
  by_contra! hn
  have hw' : w ≤ 0 := by omega
  have he := hk.weight.trans (mul_nonpos_of_nonpos_of_nonneg hw' (Int.natCast_nonneg k))
  omega

/-- The leading row of the column has only one zero, away from the
origin. At this point one can pass back to the Keller pair. -/
structure LightPoint (P Q : Plane K) (z : K) : Prop where
  nonzero : z ≠ 0
  full : (slice P 30).rootMultiplicity z = 10
  degree : (slice P 30).natDegree = 10
  scale : ∃ U V, scaleY (X^5) P = x K^10*U ∧ scaleY (X^5) Q = x K^15*V ∧
    Bound (axis 1) U 30 ∧ (slice U 30).rootMultiplicity z = 10 ∧
    Keller (translateX z U) (translateX z V) ∧ Bound (dir (-2) 1) (translateX z U) 10

theorem LightPoint.cost (h : LightPoint P Q z) (g : Fraction P (y K^j*Q) 30 A R)
    (ha : A ≠ 0) (hr : slice R 29 ≠ 0) :
    A.rootMultiplicity z+10 ≤ (slice R 29).rootMultiplicity z+j/2 := by
  obtain ⟨U,V,hp,hq,hu,ho,hk,hw⟩ := h.scale
  have he : scaleY (X^5) (y K^j*Q) = x K^(5*j+15)*(y K^j*V) := by
    rw [map_mul,hq,map_pow,show scaleY (X^5) (y K) = x K^5*y K by
      rw [scaleY,subst_y,map_pow,along_X],mul_pow,← pow_mul,pow_add]
    ring
  have hs : slice (scaleY (X^5) R) (30-1) = X^(5*29)*slice R 29 := by
    rw [slice_scaleY,← pow_mul]
  have ht := (g.scale hp he).half_cost hu hk (bound_y_pow K j)
    (by intro e; simp [e] at ho)
    (by rw [hs]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hr)
    (by rw [ho]; decide) (by rw [ho]; exact hw)
  rwa [hs,mul_comm A,X_order ha h.nonzero,X_order hr h.nonzero,ho] at ht

/-- The two order estimates are disjoint, so one can add them before
comparing against the degree at infinity. -/
theorem LightPoint.combine (h : LightPoint P Q z) (g : Fraction P (y K^j*Q) 30
    (slice P 30 ^ l) R) (hr : slice R 29 ≠ 0) (he : X^i ∣ slice R 29) :
    (slice P 30 ^ l).natDegree+10+i ≤ (slice R 29).natDegree+j/2 := by
  have hn : slice P 30 ≠ 0 := fun hx => by have := h.degree; simp [hx] at this
  have hc := h.cost g (pow_ne_zero l hn) hr
  have ht := Cover.two_orders hr h.nonzero
  have hi : i ≤ (slice R 29).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hr,map_zero,sub_zero]
    exact he
  rw [order_pow hn,h.full] at hc
  rw [natDegree_pow,h.degree]
  omega

theorem light_slope {H : Plane K} (h : Horizontal P Q H 2 3 75 15)
    (hz : (row H).rootMultiplicity z = 5) :
    Bound (dir (-2) 1) (translateX z P) 10 := by
  have n := h.translate z
  have hy := n.minimal.horizontal n.left
  obtain ⟨_,_,hh⟩ := Opposite.first_slope n.minimal n.data.left_pos
    (by rw [hz]; decide : 0 < (row H).rootMultiplicity z) hy (h.bottom z)
  obtain ⟨u,v,hc,hs⟩ := Opposite.primitive hh
  rw [hz] at hs
  obtain ⟨p,q,l,e⟩ := hs.segment hc n.minimal n.data
  rcases e.five n.minimal n.data with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · intro i hi
    have h₁ := hs.top.bound i hi
    rw [wt_mixed] at h₁
    rw [wt_dir]
    omega
  intro i hi
  have h₁ := hs.top.bound i hi
  have h₂ := hy.bound i hi
  rw [wt_mixed] at h₁
  rw [wt_axis] at h₂
  rw [wt_dir]
  omega

open MvPolynomial in
theorem light_point {H T : Plane K} {t a b : K} {k : ℕ}
    (g : Branch P Q H t 90 2 3 70 15 5 1 5 4 k) (h : Horizontal P Q T 2 3 75 15)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : scaleY (Polynomial.X^5) U = x K^10*(MvPolynomial.C a*P))
    (hq : scaleY (Polynomial.X^5) V = x K^15*(MvPolynomial.C b*Q))
    (ht : (slice U 30).eval 0 = 1) :
    ∃ z : K, LightPoint U V z := by
  have he := congrArg (fun W => slice W 30) hp
  rw [slice_scaleY,← pow_mul,slice_x_pow_mul,slice_scale] at he
  have hn : slice U 30 ≠ 0 := fun hx => by simp [hx] at ht
  have hu : slice P 30 ≠ 0 := h.top_orders.1
  have hc := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hu
  have hd : (slice U 30).natDegree = 10 := by
    have hx := congrArg natDegree he
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,
      natDegree_mul (pow_ne_zero _ X_ne_zero) hc,natDegree_X_pow,
      natDegree_mul (Polynomial.C_ne_zero.mpr ha) hu,natDegree_C,
      show (slice P 30).natDegree = 150 from h.top_orders.2.1] at hx
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree hn,hd]; decide)
  have hz' : z ≠ 0 := fun he => by subst z; exact one_ne_zero (ht.symm.trans hz)
  have h₀ := congrArg (rootMultiplicity z) he
  rw [X_order hn hz',X_order hc hz',rootMultiplicity_mul hc,rootMultiplicity_C,zero_add] at h₀
  have h₁ := (rootMultiplicity_pos hn).mpr hz
  have h₂ := (order_le_degree (slice U 30) z).trans_eq hd
  obtain ⟨α,_,hα,_,hα',_⟩ := h.powers
  have h₃ := g.step_root (h.minimal.horizontal h.left) hα hα' h.ne z
  have h₄ : (slice P 30).rootMultiplicity z = 2*(row T).rootMultiplicity z := h.top_orders.2.2 z
  have h₅ : (row T).rootMultiplicity z = 5 := by omega
  refine ⟨z,hz',by omega,hd,_,_,hp,hq,(h.minimal.horizontal h.left).bound.C_mul _,?_,?_,?_⟩
  · rw [slice_scale,rootMultiplicity_mul hc,rootMultiplicity_C,h₄,h₅]
  · obtain ⟨J,hJ,hj⟩ := (h.translate z).minimal.keller
    refine ⟨a*(b*J),mul_ne_zero ha (mul_ne_zero hb hJ),?_⟩
    rw [map_mul,map_mul,translateX,subst_C,subst_C,jac_C_mul_left,jac_C_mul_right]
    unfold translateX at hj
    rw [hj,map_mul,map_mul]
  rw [map_mul,translateX,subst_C]
  exact (light_slope h h₅).C_mul _

end J2.Residue
