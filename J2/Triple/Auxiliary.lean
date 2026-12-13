module

public import J2.Triple.Correction

/-! # A simultaneous auxiliary polynomial for two different filtrations -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple

variable {K : Type*} [Field K] [CharZero K] {P Q V : Plane K} {α p q J c : K} {a b B : ℤ}
    {g : Polynomial K}

theorem Pair.start (h : Pair P Q α p q J) (hq : Bound (dir b a) Q (16*a)) :
    ∃ c : K, c ≠ 0 ∧
      Layer 0 1 60 (localJac 12 48 P (Q^3)) 35 (Polynomial.C c * mother α^8) ∧
      Bound (dir b a) (localJac 12 48 P (Q^3)) (25*b+32*a) := by
  have h3 : (3:K) ≠ 0 := by norm_num
  have he : localJac 12 48 P (Q^3) = C (3:K)*(Q^2 * localJac 12 16 P Q) := by
    have hh := localJac_pow 12 16 P Q 3
    norm_num [map_ofNat] at hh ⊢
    rw [hh,mul_assoc]
  rw [he]
  refine ⟨3*(q^2*J),mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h.qn) h.jn),?_,?_⟩
  · have ht := (((h.fq.pow 2).mul h.fj).C_mul h3)
    rw [show Polynomial.C (3:K)*( (Polynomial.C q*mother α^4)^2*Polynomial.C J) =
      Polynomial.C (3*(q^2*J))*mother α^8 by rw [map_mul,map_mul,map_pow]; ring] at ht
    exact ht
  · exact (((hq.pow 2).mul (h.jbound _)).C_mul (3:K)).mono (by rw [dir_zero]; norm_num; omega)

theorem Pair.eliminate (h : Pair P Q α p q J) (hab : b ≤ a)
    (hp : Bound (dir b a) P (12*a)) (hq : Bound (dir b a) Q (16*a))
    (hc : c ≠ 0) (hv : Layer 0 1 48 V B g) (ht : B ≤ 48)
    (hj : Layer 0 1 60 (localJac 12 48 P V) 35 (Polynomial.C c * mother α^8))
    (hu : Bound (dir b a) (localJac 12 48 P V) (25*b+32*a)) :
    ∃ R : Plane K, ∃ f : Polynomial K, Layer 0 1 48 R 23 f ∧ f.natDegree = 23 ∧
      Bound (dir b a) (localJac 12 48 P R) (25*b+32*a) := by
  induction hn : (B-23).toNat using Nat.strong_induction_on generalizing V B g with
  | h n ih =>
    have hle := hj.top.le (h.fp.jac_bound hv)
    rcases (show 23 ≤ B by omega).eq_or_lt with he|hlt
    · subst B
      have he := h.fp.bracket hv
      change _ = ((1:ℤ):Polynomial K)*col (face (inward 0 1) (35-1*60) (localJac 12 48 P V)) at he
      rw [hj.row,Int.cast_one,one_mul] at he
      norm_num only [Int.cast_ofNat] at he
      exact ⟨V,g,hv,forced_degree h.an h.pn hc he,hu⟩
    · have hr := h.fp.rel hv hj (by omega)
      obtain ⟨U,hs,hs',hs''⟩ := h.correct hab hp hq hlt ht (hv.ne (by decide)) hr
      have hj' : Layer 0 1 60 (localJac 12 48 P (V-U)) 35 (Polynomial.C c * mother α^8) := by
        rw [localJac_sub]
        exact hj.sub_lower hs'
      have hv' : V-U ≠ 0 := by
        intro he'
        apply hj'.top.nonzero
        simp [he',localJac,radial]
      obtain ⟨B',g',hv''⟩ := layer_exists 0 1 48 hv'
      have hdrop := hv''.top.le (hv.drop hs (by decide))
      refine ih (B'-23).toNat (by omega) hv'' (by omega) hj' ?_ rfl
      rw [localJac_sub]
      exact hu.sub hs''

theorem Pair.aux (h : Pair P Q α p q J) (hab : b ≤ a)
    (hp : Bound (dir b a) P (12*a)) (hq : Bound (dir b a) Q (16*a)) :
    ∃ R : Plane K, ∃ f : Polynomial K, Layer 0 1 48 R 23 f ∧ f.natDegree = 23 ∧
      Bound (dir b a) (localJac 12 48 P R) (25*b+32*a) := by
  obtain ⟨c,hc,hj,hu⟩ := h.start hq
  exact h.eliminate hab hp hq hc (h.fq.pow 3) (by decide) hj hu

end J2.Triple
