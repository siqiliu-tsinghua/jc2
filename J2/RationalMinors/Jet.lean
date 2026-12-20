module

public import J2.RationalMinors.Rows
public import J2.Octuple363.Estimate
public import J2.Univariate.Valuation

/-! # Reading a rational minor in finite jets, in both directions -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

theorem lower (t : Table P Q B m N d M) (hn : n ≤ N) : Table P Q B m n d M := by
  intro j hj
  obtain ⟨R,hR,he⟩ := t j hj
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := hR.data
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨R,⟨hR.monic,hR.low,V,H,x K^k*Z,x K^k*T,hc,?_,?_⟩,he⟩
  · rwa [← mul_assoc,← pow_add]
  · rwa [← mul_assoc (x K^n),← pow_add]

theorem congr (ht : ∀ j ≤ 2*d, X^N ∣ M j - D*L j)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : i < N) :
    (block M I J).det.coeff i = (D^h*(block L I J).det).coeff i := by
  have he (r s) : X^N ∣ block M I J r s - (D • block L I J) r s :=
    ht _ (by specialize hI r; specialize hJ s; omega)
  rw [coeff_congr he hi,Matrix.det_smul,Fintype.card_fin]

namespace Rows

variable (t₀ : Rows P Q m d A M)
include t₀

theorem jet (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hN : 0 < N) :
    ∃ B L, Table P Q B m N d L ∧ border P = C ((slice P m).eval 0)*border B ∧
      ∀ j ≤ 2*d, X^N ∣ M j - A*slice P m*L j := by
  have read (j : ℕ) (hj : j ≤ 2*d) :
      ∃ B f, Hankel.Read P (y K^j*Q) B m N f ∧ border P = C ((slice P m).eval 0)*border B ∧
        X^N ∣ M j - A*slice P m*f := by
    obtain ⟨R,hr,he⟩ := t₀ j hj
    obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
    obtain ⟨B,W,hw,hb,hd⟩ := hr.jet hp hm ht hq hN
    exact ⟨B,_,⟨W,hw,rfl⟩,hb,he ▸ hd⟩
  obtain ⟨B,f,hf,hb,_⟩ := read 0 (by omega)
  choose! T L hL using read
  refine ⟨B,L,?_,hb,fun j hj => (hL j hj).2.2⟩
  intro j hj
  obtain ⟨hj',hb',_⟩ := hL j hj
  exact hj'.swap hf (mul_left_cancel₀ (C_ne_zero.mpr ht) (hb'.symm.trans hb))

theorem witness (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 = 1) (hn : A*slice P m ≠ 0)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (hl : ∀ {B L}, Table P Q B m n d L → border B = border P → (block L I J).det.coeff l ≠ 0) :
    ∃ i, (block M I J).det.coeff i ≠ 0 ∧ i ≤ h*(A*slice P m).natTrailingDegree+l := by
  let N := h*(A*slice P m).natTrailingDegree+l+n+1
  obtain ⟨B,L,t,hb,hd⟩ := t₀.jet hp hm (by rw [ht]; exact one_ne_zero)
    (show 0 < N by omega)
  rw [ht,map_one,one_mul] at hb
  have he := hl (lower t (by omega)) hb.symm
  have hne : (block L I J).det ≠ 0 := fun e => he (by rw [e,coeff_zero])
  have hu : ((A*slice P m)^h*(block L I J).det).natTrailingDegree ≤
      h*(A*slice P m).natTrailingDegree+l := by
    rw [natTrailingDegree_mul (pow_ne_zero _ hn) hne,trailing_pow _ hn]
    exact Nat.add_le_add_left (natTrailingDegree_le_of_ne_zero he) _
  refine ⟨_,?_,hu⟩
  rw [RationalMinors.congr hd hI hJ (by omega)]
  exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) hne)

theorem order_packet [CharZero K] [IsAlgClosed K] {c : ℤ} (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hn : A*slice P m ≠ 0)
    (hs : Octuple363.Packet P Q E F c) (hc : c*m ≤ E)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : (block M I J).det.coeff i ≠ 0) :
    (h:ℤ)*h*E ≤ ((h:ℤ)*E+i-h*(A*slice P m).natTrailingDegree-h*F)*m := by
  let N := i+(h+2*d+1)*E+1
  obtain ⟨B,L,t,_,hd⟩ := t₀.jet hp hm ht (show 0 < N by omega)
  rw [RationalMinors.congr hd hI hJ (by omega),coeff_mul] at hi
  obtain ⟨⟨k,j⟩,hkj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hsum : k+j = i := Finset.mem_antidiagonal.mp hkj
  have hk : ((A*slice P m)^h).natTrailingDegree ≤ k :=
    natTrailingDegree_le_of_ne_zero (left_ne_zero_of_mul he)
  rw [trailing_pow _ hn] at hk
  have hk' : (h:ℤ)*(A*slice P m).natTrailingDegree ≤ k := by exact_mod_cast hk
  have hj : (block L I J).det.coeff j ≠ 0 := right_ne_zero_of_mul he
  apply le_trans (Octuple363.packet_order t hm hs hc (by omega) hI hJ hj)
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

theorem order [CharZero K] [IsAlgClosed K] {c : ℤ} (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hn : A*slice P m ≠ 0)
    (hs : Moment.Ratio P Q E F c) (hc : c*m ≤ E)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hi : (block M I J).det.coeff i ≠ 0) :
    (h:ℤ)*h*E ≤ ((h:ℤ)*E+i-h*(A*slice P m).natTrailingDegree-h*F)*m := by
  refine t₀.order_packet hp hm ht hn (E := E) (F := F) ?_ hc hI hJ hi
  obtain ⟨U,p,D,hp',rfl,rfl,V,d,n,⟨S,rfl⟩,rfl,ho⟩ := hs
  refine ⟨_,_,_,hp',rfl,rfl,?_⟩
  simpa only [pow_zero,one_mul] using
    (Octuple363.Fill.term S 0 0 n d ho (show d*n ≤ 0+0*D+n*d by rw [mul_comm d]; simp))

end Rows

end J2.RationalMinors
