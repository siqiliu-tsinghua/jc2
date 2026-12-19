module

public import J2.Octuple380.Response

/-! # The bounded representative of the second variation -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open Polynomial IntegralAxis
variable {K : Type*} [Field K] {F G : Plane K} {a b c d u v w k t J : K}
    {A B D H I L V W M N f g T : K[X]} {i j n m : ℕ}

variable [CharZero K]

theorem cap (h : System A D B I W H J a b) (hm : br 1 3 A M = br 1 3 A (aux A D B I W H))
    (hne : M.natDegree ≠ 27) : M.natDegree ≤ 11 := by
  by_contra! he
  have hn := br_degree (i := 1) (l := 3) h.an (ne_zero_of_natDegree_gt he)
    (by rw [h.da]; omega)
  rw [hm,h.two,h.da] at hn
  have hh : (A^2*(C J*(C b^2+2*C a*X)) -
      2*A*B*(C (2*J*b)*X) + (3*B^2-2*A*W)*(C J*X^2)).natDegree ≤ 19 := by
    have h₁ := h.da
    have h₂ := h.db
    have h₃ := h.dw
    compute_degree
    omega
  omega

theorem System.low (h : System A D B I W H J a b) :
    ∃ (L : K[X]) (u : K), L.natDegree ≤ 11 ∧
      L = aux A D B I W H - C u*A^3 := by
  let M := aux A D B I W H
  by_cases hm : M.natDegree = 27
  · have hd : (A^3).natDegree = 27 := by rw [natDegree_pow,h.da]
    have hc : (A^3).coeff 27 ≠ 0 := by
      rw [← hd,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (pow_ne_zero 3 h.an)
    let u := M.coeff 27 / (A^3).coeff 27
    let L := M - C u*A^3
    have hz : L.natDegree ≠ 27 := by
      intro he
      have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
        (show 0 < L.natDegree by omega))
      rw [← coeff_natDegree,he] at hl
      apply hl
      rw [show L = M - C u*A^3 from rfl,coeff_sub,coeff_C_mul,div_mul_cancel₀ _ hc,sub_self]
    refine ⟨L,u,cap h ?_ hz,rfl⟩
    unfold L M
    norm_num [br,derivative_mul,derivative_pow,map_ofNat]
    ring
  exact ⟨M,0,cap h rfl hm,by simp [M]⟩

end J2.Octuple380
