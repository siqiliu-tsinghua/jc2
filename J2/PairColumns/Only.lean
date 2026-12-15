module

public import J2.PairColumns.Combine
public import J2.MomentOrder.Finite

/-! # A single heavy horizontal place and earlier weighted moments -/

@[expose] public section
noncomputable section
namespace J2.PairColumns
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V H T R : Plane K} {A : K[X]}
    {r s a b u v k m e N i j : ℕ}

theorem Series.at_zero (h : Series P Q U V m u v e) :
    Series (translateX 0 P) (translateX 0 Q) U V m u v e := by
  simp only [translateX,map_zero,add_zero,subst_id]
  exact h

theorem Series.read (h : Series P Q U V m u v e)
    (hr : NullResidue P (y K^j*Q) m) (hv : 0 < v)
    (hd : slice P m ≠ 0) (hi : i < N) : AtIndex U (y K^j*V) m N i 0 := by
  obtain ⟨A,R,hA,hr,he⟩ := hr
  obtain ⟨_,W,hp,hg⟩ := h (by omega : 0 < N) hr
  rw [he,map_zero] at hg
  have hc := zero hg ((expand_ne_zero hv).mpr (mul_ne_zero hA hd))
  exact ⟨_,W,hp,by rw [← slice_coeff]; exact X_pow_dvd_iff.mp hc i hi⟩

variable [CharZero K] [IsAlgClosed K]

theorem regular (h : Horizontal P Q T r s a b) (hz : Below P Q (r*b) j)
    (g : Fraction P (y K^j*Q) (r*b) A R) (ht : A*slice P (r*b) ≠ 0)
    (hn : slice R (r*b-1) ≠ 0) {t : K} (hl : (j+1)*(row T).rootMultiplicity t < b) :
    (A*slice P (r*b)).rootMultiplicity t ≤ (slice R (r*b-1)).rootMultiplicity t := by
  have ho := h.top_orders.2.2
  have hs : (j+1)*(slice P (r*b)).rootMultiplicity t < r*b := by
    rw [ho,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hl h.data.left_pos
  have hu := MomentOrder.finite g hz (h.minimal.horizontal h.left).bound
    (h.translate t).minimal.keller ht hn ((Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans_lt hs)
  by_contra! hc
  have hh := Nat.mul_le_mul_right (r*b) hc
  rw [Nat.succ_mul] at hh
  omega

/-- One heavy place, all other horizontal roots too light to carry
the first surviving moment. The strict inequality is tested on the cover. -/
theorem only (h : Horizontal P Q T r s a b) (hz : Below P Q (r*b) j)
    (hs : Series P Q U V (r*b) u v e)
    (hl : ∀ t : K, t ≠ 0 → (j+1)*(row T).rootMultiplicity t < b)
    (hv : 0 < v) (hk : 0 < k) (hb : k*b ≤ a) (hi : i < N)
    (he : e+u*j < i+v*((j+1)*k))
    (hc : ∀ {B W}, Piece U (y K^j*V) B W (r*b) N → X^i ∣ slice W (r*b-1)) :
    NullResidue P (y K^j*Q) (r*b) := by
  obtain ⟨hp,hd,_⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  have hh := (h.minimal.horizontal h.left).bound
  obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
  obtain ⟨l,R,g⟩ := fraction hh hm hq
  have hA := pow_ne_zero l hp
  have ht := mul_ne_zero hA hp
  refine ⟨_,_,hA,g,?_⟩
  by_contra hn
  have hi' := MomentOrder.infinity g hz hh hm hA hp hn h.minimal.keller (b := 1) (by
    intro m hi
    have hu := degree_mem hi
    rw [degree_pair,h.data.left,mul_add] at hu
    rw [hd,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
    omega) hk (by rw [hd,mul_left_comm]; exact Nat.mul_le_mul_left _ hb)
  let d := (j+1)*k-1
  have hx : (X:K[X])^d ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdv : slice P (r*b)^l*slice P (r*b) ∣ slice R (r*b-1)*X^d := by
    apply GD.dvd_of_orders ht
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hn hx)]
    by_cases ht' : t = 0
    · rw [ht',order_pow X_ne_zero,simple_order (f := (X:K[X])) (by simp) (by simp),mul_one]
      have hh' := cost hs.at_zero g hv ht hn hi hc
      have hu := Nat.lt_of_mul_lt_mul_left (a := v) (b := (slice P (r*b)^l*slice P (r*b)).rootMultiplicity 0)
        (c := (slice R (r*b-1)).rootMultiplicity 0 + (j+1)*k) (by rw [mul_add]; omega)
      unfold d
      omega
    exact (regular h hz g ht hn (hl t ht')).trans (Nat.le_add_right _ _)
  have hu := natDegree_le_of_dvd hdv (mul_ne_zero hn hx)
  rw [natDegree_mul hn hx,natDegree_X_pow] at hu
  exact hu.not_gt ((Nat.add_lt_add_left
    (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos j) hk) (by decide : 0 < 1)) _).trans_le hi')

end J2.PairColumns
