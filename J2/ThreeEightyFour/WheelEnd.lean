module

public import J2.ThreeEightyFour.WheelLinear
public import J2.ThreeEightyFour.WheelResidue
public import J2.ThreeEightyFour.WheelSplit
public import J2.Coefficients.Change

/-! # The four vanishing tests at the terminal angle -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Angle (P Q : Plane K) (J z a : K) : Prop where
  nz : J ≠ 0
  an : a ≠ 0
  left : (border P).natDegree = 9
  right : (border Q).natDegree = 12
  grid : Grid P 7 4 (-63)
  height : Bound (dir (-1) 7) P 63
  spectrum : Bound (dir (-1) 7) (Q^3-P^4) 204
  equation : localJac 9 12 P Q = MvPolynomial.C J
  centered : entry P 1 8 = 0
  link : z*entry P 4 9 = 12*a*entry P 0 9
  moment : ∃ T : Plane K, AtIndex P T 9 512 4 0 ∧ border T = C z*border Q ∧
    coeffX T 4 = C z*coeffX Q 4+C a*border Q

namespace Angle

omit [CharZero K] [IsAlgClosed K] in
theorem jac (h : Angle P Q J z a) :
    9*border P*derivative (border Q)-12*derivative (border P)*border Q = C J := by
  have he := congrArg border h.equation
  rw [border_localJac,border_C] at he
  norm_num at he
  linear_combination he

omit [CharZero K] [IsAlgClosed K] in
theorem varying (h : Angle P Q J z a) (hp : RowGap P n) (hq : RowGap Q n)
    (hn : 0 < n) (ht : n ≤ 4) :
    Variation n J (border P) (border Q) (coeffX P n) (coeffX Q n) := by
  refine ⟨hn,ht,h.nz,h.left,h.right,h.height.coeffX_le (by decide) (by omega),?_,?_,h.jac,?_⟩
  · have hh := h.spectrum.coeffX_le (i := 0) (j := 29) (by decide) (by decide)
    rwa [coeffX_zero,map_sub,map_pow,map_pow] at hh
  · have hh := h.spectrum.coeffX_le (i := n) (j := 29) (by decide) (by omega)
    rw [coeffX_sub,hq.power hn,hp.power hn] at hh
    norm_num at hh
    exact hh
  have hh := hp.jac Q hn 9 12
  have hc : coeffX (MvPolynomial.C J) n = 0 := (bound_C (axis 0) J).coeffX_zero (by omega)
  rw [h.equation,hc] at hh
  norm_num at hh
  exact hh.symm

omit [CharZero K] [IsAlgClosed K] in
theorem missing (h : Angle P Q J z a) (he : ¬ (4:ℤ) ∣ (i:ℤ)-7*j+63) :
    (coeffX P i).coeff j = 0 := by
  rw [coeffX_coeff]
  by_contra hh
  have hu := h.grid _ (MvPolynomial.mem_support_iff.mpr hh)
  rw [idx_left,idx_right] at hu
  norm_num at hu
  exact he hu

omit [CharZero K] [IsAlgClosed K] in
theorem eighth (h : Angle P Q J z a) (hn : n ≤ 4) : (coeffX P n).coeff 8 = 0 := by
  by_cases he : n = 1
  · rw [he,coeffX_coeff,h.centered]
  exact h.missing (by omega)

omit [IsAlgClosed K] in
theorem gap (h : Angle P Q J z a) (hn : n ≤ 4) : RowGap P n ∧ RowGap Q n := by
  induction n with
  | zero => exact ⟨by intro _ _ _;omega,by intro _ _ _;omega⟩
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (by omega)
    have hm : 0 < n → coeffX P n = 0 ∧ coeffX Q n = 0 := by
      intro ht
      exact (h.varying hp hq ht (by omega)).vanish
        (by simpa using h.eighth (by decide : 0 ≤ 4)) (h.eighth (by omega)) (h.missing (by omega))
    constructor
    · intro i hi hi'
      rcases Nat.lt_succ_iff.mp hi' |>.eq_or_lt with rfl|hl
      · exact (hm hi).1
      exact hp i hi hl
    intro i hi hi'
    rcases Nat.lt_succ_iff.mp hi' |>.eq_or_lt with rfl|hl
    · exact (hm hi).2
    exact hq i hi hl

omit [IsAlgClosed K] in
theorem exclude (h : Angle P Q J z a) : False := by
  obtain ⟨hp,hq⟩ := h.gap (by decide : 4 ≤ 4)
  have hg : ∀ i ≤ 9, ¬ 4 ∣ 9-i → (border P).coeff i = 0 := by
    intro i hi hn
    rw [← coeffX_zero]
    exact h.missing (by omega)
  have hv := h.varying hp hq (by decide) (by decide)
  have he := h.link
  rw [← coeffX_coeff,← coeffX_coeff,coeffX_zero] at he
  obtain ⟨hr,hs⟩ := hv.fourth (hg _ (by decide) (by decide)) (h.eighth (by decide)) he
  obtain ⟨T,ht,h₀,h₄⟩ := h.moment
  have hd := ht.differential_of_gap (by decide) (by decide) h.left (by decide) hp
  rw [h₄,h₀] at hd
  exact Wheel.contradiction h.left h.right hg h.jac h.nz h.an hr hs hd

end Angle

end J2.ThreeEightyFour.Wheel
