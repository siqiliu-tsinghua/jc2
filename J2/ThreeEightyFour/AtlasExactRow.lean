module

public import J2.ThreeEightyFour.AtlasNormRow
import J2.Local.Corrections

/-! # Realizing the degree-ten row of the norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem RayData.spike_row (h : RayData P r d) :
    ∃ e : K, e ≠ 0 ∧ Layer 1 1 (8*r) P (4*r) (C e*spike d^r) := by
  obtain ⟨e,he,ht⟩ := h.head
  have hh : (4:ℤ)*r-1*(8*r) = -((4*r:ℕ):ℤ) := by push_cast; ring
  refine ⟨e,he,?_⟩
  constructor <;> rw [hh]
  · refine ⟨h.along,?_⟩
    have hn : tripleLine d ≠ 0 := fun h₀ => spike_ne d (by
      have hu := congrArg col h₀
      rwa [tripleLine,map_mul,map_pow,map_sub,map_mul,col_C,col_y,col_x,mul_one,map_zero] at hu)
    rw [ht]
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr he) (pow_ne_zero _ hn)
  · rw [ht,map_mul,col_C,map_pow,tripleLine,map_mul,map_pow,map_sub,map_mul,
      col_C,col_y,col_x,mul_one]
    rfl

theorem quint_lead (a b c w : K) (hz : z ≠ 0) :
    Layer 1 1 7 (quint a b c z w) 7 (C z) := by
  have hx := bound_x K hor
  have hh : face hor 0 (quint a b c z w) = MvPolynomial.C z := by
    rw [quint,stem,map_sub,map_sub,map_add,map_sub,map_add,map_add,
      (bound_y K hor).face_zero (by decide),(MvPolynomial.isWeightedHomogeneous_C hor z
        ).weightedHomogeneousComponent_same,
      (hx.C_mul _).face_zero (by decide),((hx.pow 2).C_mul _).face_zero (by decide),
      ((hx.pow 3).C_mul _).face_zero (by decide),((hx.pow 4).C_mul _).face_zero (by decide),
      ((hx.pow 5).C_mul _).face_zero (by decide)]
    simp
  constructor <;> rw [one_mul,sub_self]
  · exact ⟨total_vanish _,hh.trans_ne (MvPolynomial.C_ne_zero.mpr hz)⟩
  · rw [hh,col_C]

theorem leading_jac (hz : z ≠ 0) (hj : J ≠ 0)
    (he : localJac 16 24 P Q = MvPolynomial.C J*x K^33*quint a b c z w) :
    Layer 1 1 40 (localJac 16 24 P Q) 7 (C (J*z)) := by
  rw [he,mul_assoc,map_mul]
  exact ((quint_lead a b c w hz).pad (by decide)).C_mul hj

variable [CharZero K]

theorem norm_source (hq : RayData Q 3 d)
    (hj : Layer 1 1 40 (localJac 16 24 P Q) 7 (C e)) (he : e ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ Layer 1 1 64 (localJac 16 48 P (Q^2-P^3)) 19 (C t*spike d^3) := by
  obtain ⟨l,hl,hu⟩ := hq.spike_row
  have hm := (hu.mul hj).C_mul (show (2:K) ≠ 0 by norm_num)
  refine ⟨2*(l*e),by exact mul_ne_zero (by norm_num) (mul_ne_zero hl he),?_⟩
  rw [norm_jac,map_mul,map_mul,mul_assoc (C (2:K)),mul_right_comm (C l) (C e)]
  rw [map_ofNat] at hm ⊢
  exact hm

theorem norm_spike (hp : RayData P 2 d) (hd : d ≠ 0)
    (hj : Layer 1 1 64 (localJac 16 48 P N) 19 (C t*spike d^3)) (ht : t ≠ 0)
    (hb : Bound hor N (-38)) :
    ∃ l : K, l ≠ 0 ∧ Layer 1 1 48 N 10 (C l*normTen d) := by
  have hn : face hor (-38) N ≠ 0 := by
    intro hz
    have hu := hj.top.le (hp.along.localJac (hb.drop hz) 16 48)
    exact absurd hu (by decide)
  have hh : Layer 1 1 48 N 10 (col (face hor (-38) N)) := ⟨⟨hb,hn⟩,rfl⟩
  obtain ⟨e,he,hu⟩ := hp.spike_row
  have hr := hu.bracket hh
  change ((8:ℤ):K[X])* (C e*spike d^2) * derivative (col (face hor (-38) N)) -
      ((10:ℤ):K[X])*col (face hor (-38) N)*derivative (C e*spike d^2) =
      ((1:ℤ):K[X])*col (face hor (-45) (localJac 16 48 P N)) at hr
  norm_num only [Int.cast_ofNat,Int.cast_one] at hr
  rw [one_mul,show col (face hor (-45) (localJac 16 48 P N)) = _ from hj.row,
    derivative_C_mul] at hr
  obtain ⟨l,hl,hs⟩ := spike_solution (g := col (face hor (-38) N)) hd (div_ne_zero ht he)
    (by
      apply mul_left_cancel₀ (C_ne_zero.mpr he)
      rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ he]
      linear_combination hr)
  exact ⟨l,hl,hs ▸ hh⟩

end J2.ThreeEightyFour.Atlas
