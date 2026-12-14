module

public import J2.TwoFiftyTwo.Twenty.Light

/-! # Normalized polynomial pair with a single sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Light
open TwoTen.Ten (Box back chart atZ rhs move)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K}

structure Mother (L : Polynomial K) (B : K) : Prop where
  bn : B ≠ 0
  monic : L.Monic
  degree : L.natDegree = 10
  zero : L.eval 0 ≠ 0
  pole : L.rootMultiplicity B = 7
  masses : Opposite.masses L = [7,1,1,1]
  clock : ∃ S c, Clock 3 4 (expand K 2 L) S c

def head (L : Polynomial K) := X^2*L

structure Frame (P Q : Plane K) (L : Polynomial K) (B δ J : K) : Prop where
  mother : Mother L B
  jn : J ≠ 0
  eqn : localJac 8 12 P Q = x K^17*(MvPolynomial.C J*(y K+MvPolynomial.C δ*x K))
  p : Moment.Box P 8 24
  q : Moment.Box Q 12 36
  first : border P = (head L)^2
  second : border Q = (head L)^3
  heavyP : Bound (inward 1 2) (center B P) (-14)
  heavyQ : Bound (inward 1 2) (center B Q) (-21)
  zeroP : Deep 2 8 (move (-δ) P)
  zeroQ : Deep 2 12 (move (-δ) Q)
  infinity : ∃ G, Deep 3 24 (Moment.move G (Moment.turn 8 24 P)) ∧
    Deep 3 36 (Moment.move G (Moment.turn 12 36 Q))

theorem Stage.mother [CharZero K] (h : Stage P Q z b f) (ho : Orbits f L 2 0)
    (hl : Opposite.masses L = [7,1,1,1]) : Mother L (b^2) := by
  have he : f = expand K 2 L := by rw [ho.split,pow_zero,one_mul]
  have hh := ho.total
  rw [h.degree] at hh
  exact ⟨pow_ne_zero _ h.nz,(monic_expand_iff (by decide : 0 < 2)).mp (by rw [← he]; exact h.monic),
    by omega,ho.nz,(ho.order h.nz).symm.trans h.pole,hl,by rw [← he]; exact h.clock⟩

theorem normalize_top {s : ℕ} (hz : z ≠ 0) (hp : border P = (column z L)^s) :
    border (normalized s z P) = (head L)^s := by
  rw [normalized,map_mul,border_C,hp,map_pow,← mul_pow,column,← mul_assoc,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ (pow_ne_zero 4 hz),map_one,one_mul,head]

theorem normalize_source
    (h : localJac 8 12 P Q = x K^17*(-MvPolynomial.C (-J)*(y K+MvPolynomial.C δ*x K))) :
    localJac 8 12 (normalized 2 z P) (normalized 3 z Q) =
      x K^17*(MvPolynomial.C (((z^4)⁻¹)^5*J)*(y K+MvPolynomial.C δ*x K)) := by
  have he : localJac 8 12 (normalized 2 z P) (normalized 3 z Q) =
      MvPolynomial.C (((z^4)⁻¹)^5)*localJac 8 12 P Q := by
    simp only [normalized,localJac,radial,MvPolynomial.pderiv_C_mul]
    simp only [map_pow]
    ring
  rw [he,h,map_mul,map_neg]
  ring

theorem normal_move {i j s : ℕ} (h : Deep i j (move (-δ) P)) :
    Deep i j (move (-δ) (normalized s z P)) := by
  rw [normalized,map_mul,move,subst_C]
  exact (show Bound _ _ _ from h).C_mul _

theorem normal_center {w : Weight} {d : ℤ} {s : ℕ} (h : Bound w (center B P) d) :
    Bound w (center B (normalized s z P)) d := by
  rw [normalized,map_mul,center,subst_C]
  exact h.C_mul _

theorem frame [CharZero K] [IsAlgClosed K] (g : Input U V R z J) (hz : z ≠ 0) :
    ∃ (P Q : Plane K) (L : Polynomial K) (B δ J' : K), Frame P Q L B δ J' := by
  obtain ⟨P,Q,T,δ,b,f,h,s,hp,hq⟩ := support g hz
  obtain ⟨L,ho,hl⟩ := s.orbit
  have hj := chart_jac (J := -J) hp hq (by rw [neg_neg]; exact equation h)
  have ht := HundredEight.seven_chart (s.child b (.inl rfl))
  refine ⟨normalized 2 z (back 8 (chart 24 δ P)),normalized 3 z (back 12 (chart 36 δ Q)),
    L,b^2,δ,((z^4)⁻¹)^5*J,s.mother ho hl,
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))) h.jn,
    normalize_source (return_jac hp.small hq.small hj),shape hp 2,shape hq 3,
    normalize_top hz (heavy_top hp rfl rfl ho s.first),
    normalize_top hz (heavy_top hq rfl rfl ho s.second),?_,?_,
    normal_move (zero_bound hp),normal_move (zero_bound hq),infinity h hz hp hq hj⟩
  · exact normal_center (heavy_bound hp (by decide) s.nz ht.first)
  · exact normal_center (heavy_bound hq (by decide) s.nz ht.second)

theorem Mother.monic_head (h : Mother L B) : (head L).Monic := (monic_X_pow 2).mul h.monic

theorem Mother.degree_head (h : Mother L B) : (head L).natDegree = 12 := by
  rw [head,natDegree_mul (monic_X_pow 2).ne_zero h.monic.ne_zero,natDegree_X_pow,h.degree]

theorem Frame.top (h : Frame P Q L B δ J) : (slice P 24).eval 0 = 1 := by
  rw [slice_border,h.first]
  have hd : ((head L)^2).natDegree = 24 := by rw [natDegree_pow,h.mother.degree_head]
  rw [← hd,(h.mother.monic_head.pow 2).coeff_natDegree]

theorem Frame.order (h : Frame P Q L B δ J) (a : K) :
    (border P).rootMultiplicity a =
      2*(2*X.rootMultiplicity a + L.rootMultiplicity a) := by
  rw [h.first,order_pow h.mother.monic_head.ne_zero,head,
    rootMultiplicity_mul ((monic_X_pow 2).mul h.mother.monic).ne_zero,order_pow X_ne_zero]

theorem Frame.zero_order (h : Frame P Q L B δ J) : (border P).rootMultiplicity 0 = 4 := by
  rw [h.order,row_order_zero,natTrailingDegree_X,rootMultiplicity_eq_zero h.mother.zero]

theorem Frame.heavy_order (h : Frame P Q L B δ J) : (border P).rootMultiplicity B = 14 := by
  rw [h.order,rootMultiplicity_eq_zero (by simp [IsRoot,h.mother.bn]),h.mother.pole]

theorem Frame.other_order (h : Frame P Q L B δ J) {a : K}
    (ha : a ≠ 0) (hb : a ≠ B) : (border P).rootMultiplicity a ≤ 2 := by
  rw [h.order,rootMultiplicity_eq_zero (by simp [IsRoot,ha])]
  have hh := Cover.two_orders h.mother.monic.ne_zero hb
  rw [h.mother.pole,h.mother.degree] at hh
  by_cases hn : 0 < L.rootMultiplicity a
  · have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.mother.monic.ne_zero).mpr hn,rfl⟩
    simp [h.mother.masses] at hm
    omega
  omega

end J2.TwoFiftyTwo.Twenty
