module

public import J2.ThreeEightyFour.AtlasTwelfth

/-! # Normalizing two consecutive remainders on both boundaries -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}


structure ChainData (P Q S I M D : Plane K) (z v d e : K) : Prop where
  en : e ≠ 0
  raw : Pieces P Q S (C e*I) (C (e^2)*M) (C (e^2)*D) z v d
  col_one : Polynomial.X*border I = border S
  col_two : Polynomial.X*border M = border I
  along_one : Polynomial.X*band hor (-3) I = band hor (-4) S
  along_two : Polynomial.X*band hor (-2) M = band hor (-3) I

theorem scale_out (he : e ≠ 0) (U : Plane K) : ∃ I, U = C e*I := by
  exact ⟨C e⁻¹*U,by rw [← mul_assoc,← map_mul,mul_inv_cancel₀ he,map_one,one_mul]⟩

theorem cancel_pair (he : e ≠ 0)
    (hh : Polynomial.X*(Polynomial.C e*g) = Polynomial.C e*f) :
    Polynomial.X*g = f := by
  rw [mul_left_comm] at hh
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr he) hh

theorem cancel_pair_two (he : e ≠ 0)
    (hh : Polynomial.X*(Polynomial.C (e^2)*g) = Polynomial.C e*(Polynomial.C e*f)) :
    Polynomial.X*g = f := by
  rw [← mul_assoc (Polynomial.C e),← pow_two,← map_pow] at hh
  exact cancel_pair (pow_ne_zero _ he) hh

theorem Pieces.chain [CharZero K] [IsAlgClosed K] (h : Pieces P Q S U V D z v d) :
    ∃ I M N e, ChainData P Q S I M N z v d e := by
  obtain ⟨e,he,hh,hc⟩ := h.aligned
  obtain ⟨I,rfl⟩ := scale_out he U
  obtain ⟨M,rfl⟩ := scale_out (pow_ne_zero 2 he) V
  obtain ⟨N,rfl⟩ := scale_out (pow_ne_zero 2 he) D
  simp only [band_C] at hh
  simp only [map_mul,border_C] at hc
  exact ⟨I,M,N,e,he,h,cancel_pair he hc.one,cancel_pair_two he hc.two,
    cancel_pair he hh.one,cancel_pair_two he hh.two⟩

theorem ChainData.det (h : ChainData P Q S I M D z v d e) : I^2-S*M = x K^9*D := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 h.en))
  have ht := h.raw.det
  rw [map_pow] at ht ⊢
  linear_combination ht

theorem ChainData.border_m (h : ChainData P Q S I M D z v d e) :
    Polynomial.X^2*border M = bud z v := by
  rw [pow_two,mul_assoc,h.col_two,h.col_one,h.raw.start]

theorem ChainData.m_nonzero (h : ChainData P Q S I M D z v d e) : border M ≠ 0 := by
  intro hz
  have hh := h.border_m
  rw [hz,mul_zero,bud_eq] at hh
  exact pow_ne_zero 2 (twig_ne _ _) hh.symm

theorem ChainData.m_lead [IsAlgClosed K] (h : ChainData P Q S I M D z v d e) :
    ∃ t : K, t ≠ 0 ∧ band hor (-2) M = Polynomial.C t*Polynomial.X*(Polynomial.X-Polynomial.C d) := by
  obtain ⟨t,ht,hs⟩ := h.raw.s_lead
  refine ⟨t,ht,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero)
  rw [pow_two,mul_assoc,h.along_two,h.along_one,hs,spike]
  ring

variable [CharZero K]

theorem ChainData.i_order (h : ChainData P Q S I M D z v d e) : Bound hor I (-3) := unscale h.en h.raw.u_order

theorem ChainData.m_order (h : ChainData P Q S I M D z v d e) : Bound hor M (-2) :=
  unscale (pow_ne_zero 2 h.en) h.raw.v_order

theorem ChainData.d_order (h : ChainData P Q S I M D z v d e) : Bound hor D (-1) :=
  unscale (pow_ne_zero 2 h.en) h.raw.d_order

theorem ChainData.i_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) I 7 := unscale h.en h.raw.seven

theorem ChainData.m_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) M 6 :=
  unscale (pow_ne_zero 2 h.en) h.raw.six

theorem ChainData.d_size (h : ChainData P Q S I M D z v d e) : Bound (dir 1 1) D 5 :=
  unscale (pow_ne_zero 2 h.en) h.raw.five

theorem ChainData.m_top [IsAlgClosed K] (h : ChainData P Q S I M D z v d e) : Top hor M (-2) := by
  obtain ⟨t,ht,hh⟩ := h.m_lead
  refine ⟨h.m_order,fun hz => ?_⟩
  change col (face hor (-2) M) = _ at hh
  rw [hz,map_zero] at hh
  exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr ht) Polynomial.X_ne_zero)
    (Polynomial.X_sub_C_ne_zero _) hh.symm

end J2.ThreeEightyFour.Atlas
