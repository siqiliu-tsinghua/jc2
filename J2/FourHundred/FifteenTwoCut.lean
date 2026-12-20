module

public import J2.FourHundred.FifteenTwoLeading
import J2.Local.Improve
import J2.Thirteen.Amplitude

/-! # Subtracting the multiple of the square in row four -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def cut (P Q : Plane K) (e : K) := Q-x K^4*(MvPolynomial.C e*P^2)

theorem cut_low (hi : i < 4) : coeffX (cut P Q e) i = coeffX Q i := by
  apply coeffX_eq _ hi
  exact ⟨-(MvPolynomial.C e*P^2),by rw [cut]; ring⟩

theorem cut_border : border (cut P Q e) = border Q := by
  simpa only [coeffX_zero] using cut_low (P:=P) (Q:=Q) (e:=e) (by decide : 0 < 4)

theorem cut_data (h : Data P Q J) (e : K) : Data P (cut P Q e) J := by
  refine ⟨h.small,?_,h.left,?_,?_,h.nz⟩
  · intro j i hi
    by_cases hl : i < 4
    · rw [← coeffX_coeff,cut_low hl,coeffX_coeff]
      exact h.large j i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
    rw [cut,entry_sub,h.large j _ hi,entry_pad,entry_scale,pow_two,entry_mul]
    suffices (∑ t ∈ Finset.range (k+1), ∑ u ∈ Finset.range (j+1),
        entry P t u*entry P (k-t) (j-u)) = 0 by rw [this,mul_zero,sub_zero]
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_range.mp ht
    have := Finset.mem_range.mp hu
    by_contra hn
    obtain ⟨v,hv⟩ := not_forall_not.mp (mt (h.small u t) (left_ne_zero_of_mul hn))
    obtain ⟨w,hw⟩ := not_forall_not.mp (mt (h.small (j-u) (k-t)) (right_ne_zero_of_mul hn))
    exact hi (v+w+5) (by omega)
  · rw [← coeffX_coeff,cut_low (by decide),coeffX_coeff,h.right]
  · rw [cut,localJac_sub]
    have hh : localJac 8 16 P (P^2) = 0 := by
      have u := localJac_pow 8 8 P P 2
      rw [show localJac 8 8 P P = 0 by unfold localJac; ring,mul_zero] at u
      exact u
    have ht := localJac_pad (by decide : (16:ℤ) ≤ 20) 8 P (MvPolynomial.C e*P^2)
    rw [localJac_C_mul,hh,mul_zero,mul_zero] at ht
    rw [show localJac 8 20 P (x K^4*(MvPolynomial.C e*P^2)) = 0 from ht,sub_zero,h.bracket]

theorem cut_index (h : AtIndex (P^2) Q 12 n i v) (e : K) :
    AtIndex (P^2) (cut P Q e) 12 n i v := by
  rw [cut,← mul_assoc,mul_comm _ (P^2)]
  exact h.remove _

theorem cut_four (he : coeffX Q 4 = C e*border P^2) :
    coeffX (cut P Q e) 4 = 0 := by
  rw [cut,coeffX_sub,show coeffX (x K^4*(MvPolynomial.C e*P^2)) 4 = _
    from coeffX_pad (MvPolynomial.C e*P^2) 4 0,coeffX_zero,map_mul,border_C,map_pow,he,sub_self]

end J2.FourHundred.FifteenTwo.Jet
