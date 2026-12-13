module

public import J2.Path.Arrival

/-! # Positive clocks on intermediate sides and on the crossing itself -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite

variable {K : Type*} [Field K] {P Q H : Plane K}
  {r s g M B p q u v l D c : ℕ}

structure PositiveSide (P Q H : Plane K) (r s g M B p q u v l D c : ℕ) : Prop
    extends Segment P r M B p q u v l where
  minimal : MinBad P Q
  degrees : DegreeData P.totalDegree Q.totalDegree g r s
  above : B < M
  slope : v < u
  lower : u ≤ D
  weight : (D:ℤ) = (u:ℤ)*B-v*M
  source : c = u-v
  nz : H ≠ 0
  homogeneous : IsWeightedHomogeneous (mixed u v) H D
  hx : Top (axis 0) H M
  hy : Top (axis 1) H B
  first : Top (mixed u v) P (↑(r*D:ℕ))
  second : Top (mixed u v) Q (↑(s*D:ℕ))
  powers : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
    face (mixed u v) (↑(r*D:ℕ)) P = C α*H^r ∧
    face (mixed u v) (↑(s*D:ℕ)) Q = C β*H^s
  zero : (row H).rootMultiplicity 0 = p

theorem Segment.positive [CharZero K] (h : Segment P r M B p q u v l)
    (hk : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s) (ha : B < M) :
    ∃ H, PositiveSide P Q H r s g M B p q u v l (u*B-v*M) (u-v) := by
  obtain ⟨w,hw,he⟩ := weight h.toRising hk hd
  have hw' : w+v*M = u*B := by exact_mod_cast eq_sub_iff_add_eq.mp he
  have hp := h.up.trans_le (hk.mixed_lower hd h.up h.top.bound)
  have hv : v < u := by exact_mod_cast slope_lt h.vp ha hp
  obtain ⟨H,α,β,hn,hh,ht,hx,hα,hβ,hf,hq,hg⟩ := h.toRising.mother hk hd
  have hz := h.row_order hd.left_pos hh hn hα hf
  have ht' := h.top
  rw [← he] at hh hf hq hg ht'
  rw [← Nat.cast_mul] at hf hg hq ht'
  rw [show u*B-v*M = w by omega]
  exact ⟨H,h,hk,hd,ha,hv,hw,he,rfl,hn,hh,hx,ht,ht',hq,⟨α,β,hα,hβ,hf,hg⟩,hz⟩

namespace PositiveSide

variable {L κ : Polynomial K}

theorem dp (h : PositiveSide P Q H r s g M B p q u v l D c) : 0 < D := h.up'.trans_le h.lower

theorem bp (h : PositiveSide P Q H r s g M B p q u v l D c) : 0 < B :=
  Nat.zero_lt_of_lt h.low

theorem row_degree (h : PositiveSide P Q H r s g M B p q u v l D c) :
    (row H).natDegree = M := Opposite.row_degree h.homogeneous h.hx h.up'

theorem col_degree (h : PositiveSide P Q H r s g M B p q u v l D c) :
    (col H).natDegree = B := by
  have ht := profile_top h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by rw [mixed_zero]; have := h.vp'; omega) h.nz
  exact Nat.cast_injective (ht.unique h.hy)

theorem row_ne (h : PositiveSide P Q H r s g M B p q u v l D c) : row H ≠ 0 :=
  profile_ne h.homogeneous (by decide : (0:Fin 2) ≠ 1) (by rw [mixed_one]; exact h.up.ne') h.nz

theorem col_ne (h : PositiveSide P Q H r s g M B p q u v l D c) : col H ≠ 0 :=
  profile_ne h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by rw [mixed_zero]; exact neg_ne_zero.mpr h.vp.ne') h.nz

theorem strict (h : PositiveSide P Q H r s g M B p q u v l D c) :
    c < (r+s)*D := by
  have := Nat.le_mul_of_pos_left D (Nat.add_pos_left h.degrees.left_pos s)
  have := h.vp'
  have := h.slope
  have := h.lower
  rw [h.source]; omega

theorem length (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ) : L.natDegree = l := by
  have hd := ho.orbits.total
  rw [GD.unit_degree h.row_ne,h.row_degree] at hd
  exact Nat.mul_left_cancel h.up' (Nat.add_left_cancel (hd.symm.trans h.width))

variable [CharZero K]

theorem clock (h : PositiveSide P Q H r s g M B p q u v l D c) :
    ∃ S : Polynomial K, Clock c D (row H) S (u:K) := by
  obtain ⟨_,_,hp,_,he,_⟩ := h.powers
  have ha := h.minimal.keller.aux h.first (Nat.cast_pos.mpr (Nat.mul_pos h.degrees.left_pos h.dp))
    (by rw [mixed_zero,mixed_one]; have := h.slope; omega)
  rw [he] at ha
  obtain ⟨G,hG,hj⟩ := ha.of_power h.nz hp h.degrees.left_pos
  rw [h.source]
  exact ⟨row G,mixed_clock h.up' h.slope h.dp h.homogeneous h.nz hG hj⟩

theorem positions [IsAlgClosed K] (h : PositiveSide P Q H r s g M B p q u v l D c) :
    D ∣ M-B ∧ ∃ L κ, GD.Positions c D u ((M-B)/D) p (row H) L κ := by
  obtain ⟨_,he⟩ := h.clock
  have hs : GD.Supported u M (row H) := by
    intro i hi
    have h₁ : (row H).coeff (row H).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr he.nz
    obtain ⟨j,hj⟩ := mixed_steps h.primitive h.up' h.vp' h.homogeneous hi h₁
      (Polynomial.le_natDegree_of_ne_zero hi)
    rw [← h.row_degree]
    exact (Nat.modEq_iff_dvd' (Polynomial.le_natDegree_of_ne_zero hi)).mpr ⟨j,by omega⟩
  obtain ⟨j,L,κ,hj,hp⟩ := GD.positions he hs (by have := h.vp'; have := h.slope; omega)
    (by rw [h.zero,h.row_degree]; exact h.left)
  rw [h.row_degree,h.source,Nat.sub_mul,mul_add,mul_one,mul_left_comm D u j] at hj
  have hw : D+v*M = u*B := by exact_mod_cast eq_sub_iff_add_eq.mp h.weight
  have hd : M-B = D*j := Nat.mul_left_cancel h.up' (by rw [Nat.mul_sub]; omega)
  rw [h.zero] at hp
  exact ⟨⟨j,hd⟩,L,κ,by rw [hd,Nat.mul_div_cancel_left _ h.dp]; exact hp⟩

end PositiveSide
end J2
