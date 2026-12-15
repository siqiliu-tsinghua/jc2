module

public import J2.OuterFour.Simple

/-! # Normalization of the leading polynomial and its second-order pole divisor -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

open GD Opposite SevenPairs
variable {H E S : K[X]} {α : K}

def face (H : K[X]) (j : ℕ) := (X-1)^4*X^(j/2)*H

theorem Residual.face_scale (r : Residual L H (w^2) (3-j/2))
    (hj : j = 0 ∨ j = 4) (hw : w ≠ 0) (ha : a ≠ 0) :
    scale (a^2*(w^2)^7)⁻¹ w (C (a^2)*X^(j/2)*L) = face (scaled (w^2) H) j := by
  rw [scale,r.mult,map_mul,map_mul,Good.dilate_C,map_pow (Good.dilate _),Good.dilate_X,map_mul,map_pow (Good.dilate _),
    map_sub,Good.dilate_X,Good.dilate_C,← mul_sub_one,mul_pow,mul_pow,face,scaled,r.degree]
  rw [← map_pow,← map_pow]
  have he : (a^2*(w^2)^7)⁻¹*a^2*(w^2)^(j/2)*(w^2)^4 = ((w^2)^(3-j/2))⁻¹ := by
    rcases hj with rfl|rfl <;> norm_num <;> field_simp
  rw [← he,map_mul,map_mul,map_mul]
  ring

theorem descend_dvd (h : expand K 2 f ∣ expand K 2 v*expand K 2 D) : f ∣ v*D := by
  rw [← map_mul] at h
  obtain ⟨p,hp⟩ := h
  have he := congrArg (contract 2) hp
  rw [contract_expand 2 (by decide),mul_comm _ p,contract_mul_expand (by decide : 2 ≠ 0),mul_comm _ f] at he
  exact ⟨_,he⟩

theorem scale_pole (h : f ∣ v*cover (w^2) j) (hw : w ≠ 0) (hs : s ≠ 0) (c : K) :
    scale s w f ∣ scale c w v*cover 1 j := by
  have hd := map_dvd (Good.dilate (w^2)) h
  rw [map_mul,cover,map_mul,map_pow,Good.dilate_X,map_pow (Good.dilate _),map_sub,Good.dilate_X,
    Good.dilate_C,← mul_sub_one,mul_pow,mul_pow] at hd
  have he : Good.dilate (w^2) f ∣ Good.dilate (w^2) v*cover 1 j := by
    have hh : C (((w^2)^(j/4))*(w^2)^2)*(Good.dilate (w^2) v*cover 1 j) =
        Good.dilate (w^2) v*(C (w^2)^(j/4)*X^(j/4)*(C (w^2)^2*(X-1)^2)) := by
      simp only [cover,map_one,map_mul,map_pow]
      ring
    rw [← hh] at hd
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simp [hw]))).dvd_mul_left.mp hd
  rw [scale,scale,mul_assoc]
  rw [← (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs)).dvd_mul_left]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)

theorem Split.satellite [CharZero K] [IsAlgClosed K] (e : Split g L j) (S : Stage P Q a g)
    (hf : stem a g = expand K 2 f) (hr : Physical.Root (lower P) f u v h)
    (hj : localJac 6 8 (lower P) (upper Q) = MvPolynomial.C J*x K^9)
    (r : Residual L H (w^2) (3-j/2)) (hw : w ≠ 0) (hz : g.rootMultiplicity w = 4)
    (hd : expand K 2 f ∣ expand K 2 v*expand K 2 (cover (w^2) j)) :
    ∃ z, (scaled (w^2) H).eval z = 0 ∧ Simple f h (w^2*z) J := by
  obtain ⟨b,hb,hm⟩ := e.root (n := 1) (.inl rfl)
  have he : b^2 ≠ w^2 := by
    intro hu
    rw [e.order hw] at hz
    rw [e.order hb,hu,hz] at hm
    contradiction
  have hn : (expand K 2 (cover (w^2) j)).eval b ≠ 0 := by
    simp [cover,hb,sub_ne_zero.mpr he]
  have hh := simple (D := expand K 2 (cover (w^2) j)) (z := b) (S.child b 1 hm (by decide)) hr
    (by rw [S.second,hf]) hj hd hn (by rw [← hf,S.ord,hm]) hb
  have hl : L.IsRoot (b^2) := by
    rw [e.order hb] at hm
    exact (rootMultiplicity_pos e.ne).mp (hm.trans_gt (by decide : 0 < 1))
  rw [IsRoot,r.mult,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hl
  have hx := (mul_eq_zero.mp hl).resolve_left (pow_ne_zero 4 (sub_ne_zero.mpr he))
  refine ⟨b^2/w^2,?_,by rw [mul_div_cancel₀ _ (pow_ne_zero 2 hw)]; exact hh⟩
  rw [scaled,eval_mul]
  change _*(H.comp (C (w^2)*X)).eval _ = 0
  rw [eval_comp,eval_mul,eval_C,eval_C,eval_X,mul_div_cancel₀ _ (pow_ne_zero 2 hw),hx,mul_zero]

end J2.OuterFour
