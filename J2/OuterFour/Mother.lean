module

public import J2.OuterFour.Factor

/-! # A normalized order-seventeen GD jet for both fourfold configurations -/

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

structure Mother (H : K[X]) (n : ℕ) : Prop where
  monic : H.Monic
  degree : H.natDegree = n
  zero : H.eval 0 ≠ 0
  point : H.eval 1 ≠ 0
  jet : ∃ G, Jet 3 2 17 ((1-X)^6*H.reverse) G ∧ G.natDegree ≤ 16-n

def scaled (α : K) (H : K[X]) := C (α^H.natDegree)⁻¹*Good.dilate α H

theorem scaled_monic (hm : H.Monic) (ha : α ≠ 0) :
    (scaled α H).Monic ∧ (scaled α H).natDegree = H.natDegree := by
  have he : (scaled α H).coeff H.natDegree = 1 := by
    rw [scaled,coeff_C_mul,coeff_dilate,hm.coeff_natDegree,one_mul,inv_mul_cancel₀ (pow_ne_zero _ ha)]
  have hd := le_antisymm (show (scaled α H).natDegree ≤ H.natDegree from
    (natDegree_C_mul_le ..).trans (dilate_degree ..)) (le_natDegree_of_ne_zero (he.trans_ne one_ne_zero))
  exact ⟨by rw [Monic,← coeff_natDegree,hd,he],hd⟩

theorem scaled_reverse (hm : H.Monic) (ha : α ≠ 0) :
    (scaled α H).reverse = Good.dilate α⁻¹ H.reverse := by
  ext i
  rw [coeff_reverse,(scaled_monic hm ha).2,scaled,coeff_C_mul,coeff_dilate,
    coeff_dilate,coeff_reverse]
  by_cases hi : i ≤ H.natDegree
  · rw [revAt_le hi,inv_pow]
    have hu : α^H.natDegree = α^(H.natDegree-i)*α^i := by rw [← pow_add,Nat.sub_add_cancel hi]
    rw [hu]
    field_simp
  rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i)]
  ring

theorem Split.mother [CharZero K] [IsAlgClosed K] (e : Split g L j) (S : Stage P Q a g)
    (r : Residual L H α (3-j/2)) (ha : α ≠ 0) : Mother (scaled α H) (3-j/2) := by
  have hm : L.Monic := by rw [r.mult]; exact ((monic_X_sub_C _).pow 4).mul r.monic
  obtain ⟨hs,hd⟩ := scaled_monic r.monic ha
  refine ⟨hs,hd.trans r.degree,?_,?_,?_⟩
  · rw [scaled,eval_mul,eval_C]
    change _ * (H.comp (C α*X)).eval 0 ≠ 0
    simp [ha,r.zero]
  · rw [scaled,eval_mul,eval_C]
    change _ * (H.comp (C α*X)).eval 1 ≠ 0
    simp [ha,r.point]
  obtain ⟨T,hT⟩ := S.clock
  let F := (X-C α)^6*H
  have hf : F.Monic := ((monic_X_sub_C _).pow 6).mul r.monic
  have he : L.reverse^5 = (rad L).reverse^2*F.reverse^3 := by
    rw [r.span,r.mult,show F = _ from rfl,reverse_mul_of_domain,reverse_mul_of_domain,
      reverse_mul_of_domain,reverse_pow,reverse_pow]
    ring
  have hl : 0 < L.natDegree := by
    have := e.total
    rw [S.degree] at this
    have := e.shape
    omega
  obtain ⟨G,hG,hD⟩ := e.radical_jet hT (by decide) hl hm (k := 17) (by decide)
    (by rw [S.degree]) (reverse_origin hf) he
  have hv : Good.dilate α⁻¹ F.reverse = (1-X)^6*(scaled α H).reverse := by
    have hx : (X-C α).reverse = 1-C α*X := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
    rw [show F = _ from rfl,reverse_mul_of_domain,reverse_pow,hx,map_mul,map_pow,map_sub,
      map_one,map_mul,Good.dilate_C,Good.dilate_X,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,
      one_mul,scaled_reverse r.monic ha]
  rw [r.span,natDegree_mul (X_sub_C_ne_zero _) r.monic.ne_zero,natDegree_X_sub_C,r.degree] at hD
  exact ⟨_,hv ▸ jet_dilate hG α⁻¹,(dilate_degree ..).trans (by omega)⟩

end J2.OuterFour
