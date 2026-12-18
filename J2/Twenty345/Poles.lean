module

public import J2.Twenty345.Extras
public import J2.Residue.Piece

/-! # The clock with two multiple poles and simple complementary poles -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] {z w r : F} {j k : ℕ} {G U V : Polynomial F}

theorem pair_clock (hn : z ≠ w) (hz : G.eval z ≠ 0) (hw : G.eval w ≠ 0)
    (hu : U.natDegree < j) (hv : V.natDegree < k) (hg : 0 < G.natDegree)
    (h₁ : (X-C z)^j ∣ U*((X-C w)^k*G) - C r)
    (h₂ : (X-C w)^k ∣ V*((X-C z)^j*G) - C r)
    (h₃ : G ∣ derivative G*((X-C z)^j*(X-C w)^k)+C r) :
    derivative G*((X-C z)^j*(X-C w)^k) - (U*(X-C w)^k+V*(X-C z)^j)*G = -C r := by
  have hc : IsCoprime ((X-C z)^j) ((X-C w)^k) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit).pow
  have ht : IsCoprime ((X-C z)^j*(X-C w)^k) G :=
    (Residue.coprime_linear hz).pow_left.mul_left (Residue.coprime_linear hw).pow_left
  have hdeg : ((X-C z)^j*(X-C w)^k*G).natDegree = j+k+G.natDegree := by
    have h₄ := (monic_X_sub_C z).pow j
    have h₅ := (monic_X_sub_C w).pow k
    rw [(h₄.mul h₅).natDegree_mul' (ne_zero_of_natDegree_gt hg), h₄.natDegree_mul h₅,
      natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one]
  rw [← sub_eq_zero]
  apply eq_zero_of_dvd_of_natDegree_lt (p := (X-C z)^j*(X-C w)^k*G)
  · apply ht.mul_dvd
    · apply hc.mul_dvd
      · obtain ⟨p,hp⟩ := h₁
        refine ⟨derivative G*(X-C w)^k-V*G-p,?_⟩
        linear_combination -hp
      obtain ⟨p,hp⟩ := h₂
      refine ⟨derivative G*(X-C z)^j-U*G-p,?_⟩
      linear_combination -hp
    rw [sub_neg_eq_add,sub_add_eq_add_sub]
    exact dvd_sub h₃ (dvd_mul_left G _)
  rw [hdeg]
  apply (natDegree_sub_le ..).trans_lt
  rw [natDegree_neg,natDegree_C]
  apply max_lt _ (by omega)
  apply (natDegree_sub_le ..).trans_lt
  apply max_lt
  · apply natDegree_mul_le.trans_lt
    apply (Nat.add_le_add (natDegree_derivative_le _) natDegree_mul_le).trans_lt
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  apply natDegree_mul_le.trans_lt
  apply (Nat.add_le_add_right (natDegree_add_le ..) _).trans_lt
  apply (Nat.add_le_add_right (max_le_max natDegree_mul_le natDegree_mul_le) _).trans_lt
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

end J2.Twenty345
