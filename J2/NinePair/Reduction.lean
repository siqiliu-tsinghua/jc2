module

public import J2.NinePair.Read
public import J2.Ninefold.Reduction

/-! # The two possible leading defects at eleven -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial GD Ninefold

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical
variable [CharP K 11]

private theorem high :
    (1+(X : K[X]))^22-(1+2*X)^11 = X^22 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [show (22:ℕ) = 11*2 by decide,pow_mul,pow_mul,add_pow_char _ _ 11,add_pow_char _ _ 11,
    show (2:K[X])*X = X+X by ring,add_pow_char _ _ 11]
  ring

private theorem unique (h : Model f g) (hd : L.natDegree < 22) (hl : L.eval 0 = 1)
    (he : f^3-L^2 = X^22*T) : defect f g = T.eval 0 := by
  have hh : Agree 22 (g^2) (L^2) := h.agree.trans ⟨T,he⟩
  have hn : (g+L).eval 0 ≠ 0 := by
    rw [eval_add,hl,← coeff_zero_eq_eval_zero,h.right,one_add_one_eq_two]
    exact two_ne
  rw [Agree,sq_sub_sq,xpow_cancel hn] at hh
  have hm : g = L := by
    apply sub_eq_zero.mp
    by_contra hne
    have := natDegree_le_of_dvd hh hne
    rw [natDegree_X_pow] at this
    have := natDegree_sub_le g L
    have := h.second
    omega
  rw [defect,hm,he,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]

theorem mod_eight (h : Model f g) (hf : f = eight 1) : defect f g = 1 := by
  let A : K[X] := 1+X
  let B : K[X] := 1+2*X
  have ha : A.natDegree ≤ 1 := by unfold A; compute_degree!
  have hb : B.natDegree ≤ 1 := by unfold B; compute_degree!
  have he : f = A^8*B := by simp [A,B,hf,eight,map_ofNat]
  have hu : f^3-(A*B^7)^2 = X^22*(A^2*B^3) := by
    rw [he,← high]
    change (A^8*B)^3-(A*B^7)^2 = (A^22-B^11)*(A^2*B^3)
    ring
  rw [unique h (by
    refine lt_of_le_of_lt (natDegree_mul_le (p := A) (q := B^7)) ?_
    rw [natDegree_pow]; omega) (by simp [A,B]) hu]
  simp [A,B]

theorem mod_five (h : Model f g) (hf : f = five 1) : defect f g = -1 := by
  let A : K[X] := 1+X
  let B : K[X] := 1+2*X
  have ha : A.natDegree ≤ 1 := by unfold A; compute_degree!
  have hb : B.natDegree ≤ 1 := by unfold B; compute_degree!
  have he : f = B^5 := by simp [B,hf,five,map_ofNat]
  have hu : f^3-(B^2*A^11)^2 = X^22*(-(B^4)) := by
    rw [he,← high]
    change (B^5)^3-(B^2*A^11)^2 = (A^22-B^11)*(-(B^4))
    ring
  rw [unique h (by
    refine lt_of_le_of_lt (natDegree_mul_le (p := B^2) (q := A^11)) ?_
    rw [natDegree_pow,natDegree_pow]; omega) (by simp [A,B]) hu]
  simp [B]

theorem reduction (h : Model f g) (hr : Root L f g) (hf : f = eight 1 ∨ f = five 1) :
    L.coeff 5 = -1 ∧ (defect f g = 1 ∨ defect f g = -1) := by
  have he : (10:K) = -1 := by
    have hh : (11:K) = 0 := by rw [← Nat.cast_ofNat,CharP.cast_eq_zero _ 11]
    linear_combination hh
  rcases hf with hf|hf
  · exact ⟨by rw [hr.eight hf (by decide)]; norm_num [kEight]; exact he,.inl (mod_eight h hf)⟩
  exact ⟨by rw [hr.five hf (by decide)]; norm_num [kFive]; exact he,.inr (mod_five h hf)⟩

end J2.NinePair
