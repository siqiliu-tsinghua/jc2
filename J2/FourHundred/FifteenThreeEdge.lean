module

public import J2.FourHundred.FifteenThreeOutput
import J2.Check.Local

/-! # Reading a single coefficient of the local bracket at the upper edge -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

structure System (P Q : Plane K) (J : K) : Prop where
  first : MonicY P 6
  second : MonicY Q 10
  small : Bound (dir 5 4) P 24
  large : Bound (dir 5 4) Q 40
  flat : slice P 5 = 0
  nonzero : J ≠ 0
  rhs : Output (localJac 3 5 P Q) J

theorem Board.system [CharZero K] (h : Board P Q g f J) (he : slice P 5 = 0) :
    System P Q J := ⟨h.first,h.second,h.small,h.large,he,h.nonzero,h.output⟩

theorem Output.missing (h : Output H J) (hj : 0 < j) (hi : 3*(4-j) < i ∨ 4 < j) :
    entry H i j = 0 := by
  rw [← slice_coeff]
  by_cases h₁ : 4 < j
  · rw [h.above j h₁,coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  interval_cases j
  · have := h.one; omega
  · have := h.two; omega
  · have := h.three; omega
  · rw [h.four,natDegree_C]; omega

theorem Output.extreme (h : Output H J) : entry H 12 0 ≠ 0 := by
  rw [← slice_coeff,← h.constant]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by
    rw [h.constant]; decide : 0 < (slice H 0).natDegree))

def bracketTerm (P Q : Plane K) (i j : ℕ) (s : ℕ × ℕ) : K :=
  ((3-s.1:K)*↑(j+1-s.2:ℕ)-(s.2:K)*(5-↑(i-s.1:ℕ))) *
    entry P s.1 s.2 * entry Q (i-s.1) (j+1-s.2)

theorem bracket_sum (P Q : Plane K) (i j : ℕ) :
    entry (localJac 3 5 P Q) i j =
    ∑ s ∈ Finset.range (i+1) ×ˢ Finset.range (j+2), bracketTerm P Q i j s := by
  have he : y K*localJac 3 5 P Q =
      radial 3 P*(MvPolynomial.X 1*MvPolynomial.pderiv 1 Q) -
      (MvPolynomial.X 1*MvPolynomial.pderiv 1 P)*radial 5 Q := by unfold localJac y; ring
  rw [← slice_coeff,← slice_y_mul, slice_coeff,he,entry_sub,entry_mul,entry_mul,
    Finset.sum_product]
  simp only [Check.entry_euler,Check.entry_radial,idx_right,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold bracketTerm
  push_cast
  ring

def Spot (i j : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ u v : ℕ, (u,v) ∈ S ↔ u ≤ i ∧ v ≤ j+1 ∧ 5*u+4*v ≤ 24 ∧
    5*(i-u)+4*(j+1-v) ≤ 40 ∧ v ≠ 5

theorem System.read (h : System P Q J) {S : Finset (ℕ × ℕ)} (hs : Spot i j S) :
    entry (localJac 3 5 P Q) i j = ∑ s ∈ S, bracketTerm P Q i j s := by
  rw [bracket_sum]
  symm
  apply Finset.sum_subset
  · rintro ⟨u,v⟩ hv
    obtain ⟨hu,hv,_⟩ := (hs u v).mp hv
    simp only [Finset.mem_product,Finset.mem_range]
    omega
  rintro ⟨u,v⟩ hv hn
  simp only [Finset.mem_product,Finset.mem_range] at hv
  rw [bracketTerm]
  by_cases hp : entry P u v = 0
  · simp [hp]
  by_cases hq : entry Q (i-u) (j+1-v) = 0
  · simp [hq]
  apply (hn ((hs u v).mpr ?_)).elim
  have ha := h.small _ (MvPolynomial.mem_support_iff.mpr hp)
  have hb := h.large _ (MvPolynomial.mem_support_iff.mpr hq)
  rw [wt_dir,idx_left,idx_right] at ha hb
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rintro rfl
  rw [← slice_coeff,h.flat,coeff_zero] at hp
  contradiction

theorem System.first_top (h : System P Q J) : entry P 0 6 = 1 := by
  rw [← slice_coeff,h.first.top,coeff_one_zero]

theorem System.second_top (h : System P Q J) : entry Q 0 10 = 1 := by
  rw [← slice_coeff,h.second.top,coeff_one_zero]

end J2.FourHundred.FifteenThree
