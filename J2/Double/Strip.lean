module

public import J2.Residue.Reverse
public import J2.Double.Normalize
public import J2.Sieve.Grid

/-!
# A square and cube with a direct column chart

The crossing ends on the highest vertex. The assumption on the
unshifted root records the single simple root needed for the other
poles. Both the vertical degrees and the chart parameters are free.
-/

@[expose] public section
noncomputable section
namespace J2.Double

open Residue
variable {K : Type*} [Field K] {P Q R H : Plane K} {D c B k M g u γ i : ℕ}
  {z J : K} {f : Polynomial K}

structure Column (D c B k : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  monic : f.Monic
  deg : f.natDegree = B
  root : f.rootMultiplicity 0 = k
  simple : ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = 1
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = MvPolynomial.C J*x K^(5*D-c)
  dp : 0 < D
  bound : c ≤ 5*D

structure Strip (D c B k γ : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Column D c B k P Q f J where
  table : Table P Q R (2*B) (3*B) γ

theorem Column.source (h : Column D c B k P Q f J) : Source P Q (2*D) (3*D) c :=
  ⟨J,by rw [← Nat.cast_add,show 2*D+3*D = 5*D by omega,← Nat.cast_sub h.bound,Int.toNat_natCast]
        exact h.equation⟩

open MvPolynomial in
theorem strip [CharZero K] (h : Branch P Q H z g 2 3 M B u 1 D c k)
    (hγ : γ = u+1) (he : D+g = B*γ) (hs : (col H).rootMultiplicity 0 = 1) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Strip D c B k γ U V R f J := by
  let U := centerFace (mixed u 1) (↑(2*D:ℕ)) 1 (z^u) P
  let V := centerFace (mixed u 1) (↑(3*D:ℕ)) 1 (z^u) Q
  let f := movedCol H (z^u)
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.col_chart.equation
  obtain ⟨hn,hd,ht,hs'⟩ := h.moved
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv hf hg
  have hU : Level (dir 1 γ) U (2*B) := by
    have ht := centerFace_column hu (by omega) (z^u)
    rw [h.degrees.left,← Nat.cast_add,show 2*D+2*g = 2*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht
  have hV : Level (dir 1 γ) V (3*B) := by
    have ht := centerFace_column hv (by omega) (z^u)
    rw [h.degrees.right,← Nat.cast_add,show 3*D+3*g = 3*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht
  let a := f.leadingCoeff⁻¹
  let b := a^2/p
  let c := a^3/q
  let g := f*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hn
  have h₁ : g.natDegree = B := by
    dsimp only [g]; rw [Polynomial.natDegree_mul_C ha]; exact hd
  have h₂ : g.rootMultiplicity 0 = k := by
    dsimp only [g]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hn (Polynomial.C_ne_zero.mpr ha)),
      Polynomial.rootMultiplicity_C,add_zero]
    exact ht
  have h₃ : border (C b*U) = g^2 := by
    rw [map_mul,border_C,show border U = Polynomial.C p*f^2 from centerFace_border hu hf _,
      ← mul_assoc,← map_mul,show b*p = a^2 from div_mul_cancel₀ _ hp,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have h₄ : border (C c*V) = g^3 := by
    rw [map_mul,border_C,show border V = Polynomial.C q*f^3 from centerFace_border hv hg _,
      ← mul_assoc,← map_mul,show c*q = a^3 from div_mul_cancel₀ _ hq,map_pow,mul_comm]
    exact (mul_pow f _ _).symm
  have hγ' : 0 < γ := by omega
  have hU' := hU.C_mul b
  have hV' := hV.C_mul c
  have hw : MonicY (C b*U) (2*B) := by
    refine ⟨hU'.axis_of_level (by simpa using hγ'),?_⟩
    have hd' : (g^2).natDegree = 2*B := by rw [Polynomial.natDegree_pow,h₁]
    change Bound (dir 1 γ) _ ((↑(2*B:ℕ))*(γ:ℤ)) at hU'
    rw [hU'.slice_corner,h₃,← hd',Polynomial.coeff_natDegree,(hm.pow 2).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (by have := h.edge.height; omega) hγ' hU' hV'
  refine ⟨C b*U,C c*V,R,g,b*c*J,⟨hm,h₁,h₂,⟨-(z^u),neg_ne_zero.mpr
    (pow_ne_zero _ h.root_ne),?_⟩,h₃,h₄,mul_ne_zero (mul_ne_zero
    (div_ne_zero (pow_ne_zero _ ha) hp) (div_ne_zero (pow_ne_zero _ ha) hq)) hJ,?_,
    h.edge.dp,h.col_chart.bound⟩,hr⟩
  · unfold g
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hn (Polynomial.C_ne_zero.mpr ha)),
      Polynomial.rootMultiplicity_C,add_zero]
    exact hs'.trans hs
  · rw [localJac_scale]
    unfold U V
    rw [hj,← mul_assoc,← map_mul]

end J2.Double
