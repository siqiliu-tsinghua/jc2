module

public import J2.Residue.Reverse
public import J2.Double.Normalize
public import J2.Sieve.Grid

/-!
# The (24,9) corner for the degree pair (66,99)

The two cases share the same table. We keep the full border of degree
eighteen, as well as the local chart at the selected root.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine

open Residue
variable {K : Type*} [Field K] {P Q R H : Plane K} {k i : ℕ}
  {z J : K} {f : Polynomial K}

structure Data (k : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop where
  table : Table P Q R 18 27 4
  monic : f.Monic
  deg : f.natDegree = 9
  root : f.rootMultiplicity 0 = k
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac 6 9 P Q = MvPolynomial.C J*x K^13

theorem Data.source (h : Data k P Q R f J) : Source P Q 6 9 2 :=
  ⟨J,by norm_num; exact h.equation⟩

structure Cluster (k : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop where
  jet : ∃ B : Plane K, Piece P Q B R 18 30 ∧ border B = border P
  fourth : entry R 4 17 = 0
  monic : f.Monic
  deg : f.natDegree = 9
  root : f.rootMultiplicity 0 = k
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  equation : localJac 6 9 P Q = MvPolynomial.C J*x K^13

theorem Cluster.source (h : Cluster k P Q R f J) : Source P Q 6 9 2 :=
  ⟨J,by norm_num; exact h.equation⟩

open MvPolynomial in
theorem input [CharZero K] (h : Branch P Q H z 33 2 3 24 9 3 1 3 2 k) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Data k U V R f J := by
  let U := centerFace (mixed 3 1) 6 1 (z^3) P
  let V := centerFace (mixed 3 1) 9 1 (z^3) Q
  let f := movedCol H (z^3)
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.col_chart.equation
  obtain ⟨hn,hd,ht,_⟩ := h.moved
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  norm_num at hu hv hf hg hj
  have hU : Bound (dir 1 4) U (18*4) := by
    have he := centerFace_column hu (by decide) (z^3)
    rw [h.degrees.left] at he
    norm_num at he ⊢
    exact he
  have hV : Bound (dir 1 4) V (27*4) := by
    have he := centerFace_column hv (by decide) (z^3)
    rw [h.degrees.right] at he
    norm_num at he ⊢
    exact he
  let a := f.leadingCoeff⁻¹
  let b := a^2/p
  let c := a^3/q
  let g := f*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hn
  have h₁ : g.natDegree = 9 := by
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
  have hu' : Bound (dir 1 (↑(4:ℕ))) (C b*U) (↑(18:ℕ)*↑(4:ℕ)) := by
    norm_num; exact hU.C_mul b
  have hv' : Bound (dir 1 (↑(4:ℕ))) (C c*V) (↑(27:ℕ)*↑(4:ℕ)) := by
    norm_num; exact hV.C_mul c
  have hw : MonicY (C b*U) 18 := by
    refine ⟨hu'.axis_of_level (by decide),?_⟩
    have he : (g^2).natDegree = 18 := by rw [Polynomial.natDegree_pow,h₁]
    rw [hu'.slice_corner,h₃,← he,Polynomial.coeff_natDegree,(hm.pow 2).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (by decide) (by decide : 0 < 4) hu' hv'
  refine ⟨_,_,R,g,b*c*J,hr,hm,h₁,h₂,h₃,h₄,
    mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ ha) hp)
      (div_ne_zero (pow_ne_zero _ ha) hq)) hJ,?_⟩
  rw [localJac_scale,show localJac 6 9 U V = C J*x K^13 from hj,← mul_assoc,← map_mul]

theorem Data.reverse (h : Data k P Q R f J) :
    Source (invert 4 18 P) (invert 4 27 Q) 66 99 2 := by
  exact h.table.source h.source (by decide) (by decide) (by decide)

variable [CharZero K] [IsAlgClosed K]

theorem Data.vanish (h : Data k P Q R f J) (hi : 3 < i) : entry R i 17 = 0 := by
  by_contra he
  have h₁ := h.table.numerator _ (MvPolynomial.mem_support_iff.mpr he)
  norm_num [wt_dir] at h₁
  have h₂ := h.table.reverse_entry (u := 40-i) (show i+(40-i)+17*4 = 27*4 by omega)
  have ht := (h.table.reverse 200).global_weight (by decide)
    (show 40-i+2*66 < 200 by omega) (h₂.symm ▸ he) h.reverse (by decide)
  omega

theorem Data.cluster (h : Data k P Q R f J) : Cluster k P Q R f J :=
  ⟨⟨P,h.table.forward 30,rfl⟩,h.vanish (by decide),h.monic,h.deg,h.root,h.first,h.second,h.jn,
    h.equation⟩

end J2.NinetyNine
