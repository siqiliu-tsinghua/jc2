module

public import J2.Residue.Descent
public import J2.Residue.Paired

/-! # Factoring a power from a local value and transferring to the opposite center -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q G : Plane K} {E F m N i n : ℕ} {c : ℤ} {v z : K}

theorem Value.opposite (h : Value (center z P) (center z Q) m N i v) (hv : v ≠ 0)
    (hp : mirror P = P) (hq : mirror Q = Q) (hn : Even N) :
    ∃ w ≠ (0:K), Value (center (-z) P) (center (-z) Q) m N i w := by
  obtain ⟨B,R,h,hB,rfl⟩ := h
  have h' := h.reflect hn
  rw [mirror_center,mirror_center,hp,hq] at h'
  refine ⟨_,?_,_,_,h',?_,rfl⟩
  · rw [reflect_entry]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hv
  rw [reflect,map_mul,border_C,mirror_border,hB,Polynomial.pow_comp,
    Polynomial.X_comp,map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul]

theorem Value.factor [CharZero K] [IsAlgClosed K] (h : Value P (G*Q) m N i v)
    (hv : v ≠ 0) (hm : 0 < m) (hj : Source P Q E F c) (hc : c*m ≤ E)
    (hi : i+2*E < N) (hg : x K^n ∣ G) :
    (E:ℤ) ≤ ((E:ℤ)+i-F-n)*m := by
  obtain ⟨U,rfl⟩ := hg
  obtain ⟨B,R,hr,he,rfl⟩ := h
  rw [mul_assoc] at hr
  have hn : n ≤ i := by
    by_contra! hlt
    exact hv (hr.cancel (by omega) (dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ N by omega)
  obtain ⟨T,hT,hpad⟩ := hr.unpad
  rw [hpad,entry_pad] at hv
  rw [Nat.cast_add,show (E:ℤ)+(j+n)-F-n = (E:ℤ)+j-F by ring]
  exact hT.power_weight hm he (by omega) hv (hj.multiple U) hc

end J2.Residue
