module

public import J2.LogBlock.Restrict

/-! # The second digit of the total weight before the final scale -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

variable [CharZero K] [CharP (ResidueField O) 5]

theorem second_digit {t : ℤ} (hb : red b = 0) (ht : (t:O) = 5*b) : (25:ℤ) ∣ t := by
  have h₅ : (5:E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have hd : (5:ℤ) ∣ t := by
    apply (CharP.intCast_eq_zero_iff E 5 t).mp
    rw [← map_intCast red,ht,map_mul,map_ofNat,h₅,zero_mul]
  obtain ⟨z,rfl⟩ := hd
  rw [Int.cast_mul,Int.cast_ofNat] at ht
  have hz := mul_left_cancel₀ (by norm_num : (5:O) ≠ 0) ht
  have hu : (5:ℤ) ∣ z := by
    apply (CharP.intCast_eq_zero_iff E 5 z).mp
    rw [← map_intCast red,hz,hb]
  exact mul_dvd_mul_left 5 hu

theorem Block.mass (h : Block e P Q b U) (hb : red b = 0) :
    (5*P.natDegree+e)%25 = (4*Q.natDegree)%25 := by
  have ht := density_top h.marker h.first h.second
  rw [h.equation,mul_left_comm,coeff_C_mul] at ht
  symm
  apply Nat.modEq_iff_dvd.mpr
  apply second_digit (b := b*(X*U).coeff (e+(P.natDegree+Q.natDegree))) (by rw [map_mul,hb,zero_mul])
  push_cast
  linear_combination -ht

theorem Block.mass_at (h : Block e P Q b U) (hb : red b = 0)
    (hp : (P.map red).natDegree = i) (hq : (Q.map red).natDegree = j) :
    (5*i+e)%25 = (4*j)%25 := by
  rw [← hp,← hq,h.first.natDegree_map,h.second.natDegree_map]
  exact h.mass hb

omit [CharZero K] [CharP (ResidueField O) 5] in
theorem coprime_linear {A : K[X]} {t : K} (ha : A.eval t ≠ 0) :
    IsCoprime A (X-C t) := by
  obtain ⟨D,hD⟩ := X_sub_C_dvd_sub_C_eval (p := A) (a := t)
  refine ⟨C (A.eval t)⁻¹,-(C (A.eval t)⁻¹*D),?_⟩
  rw [show C (A.eval t)⁻¹*A+ -(C (A.eval t)⁻¹*D)*(X-C t) =
    C (A.eval t)⁻¹*(A-(X-C t)*D) by ring,← hD,sub_sub_cancel,← map_mul,inv_mul_cancel₀ ha,map_one]

omit [CharZero K] [CharP (ResidueField O) 5] in
theorem isolate {F : K[X]} (hf : F.Monic) (z : K) :
    ∃ A : K[X], A.Monic ∧ F = A*(X-C z)^F.rootMultiplicity z ∧ A.eval z ≠ 0 := by
  obtain ⟨A,he,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hf.ne_zero z
  rw [he] at hf
  exact ⟨A,((monic_X_sub_C z).pow _).of_mul_monic_left hf,
    he.trans (mul_comm _ _),mt dvd_iff_isRoot.mpr hn⟩

theorem Block.outside [IsAlgClosed K] (h : Block e P Q b U) (hb : red b = 0)
    (z : E) (hz : z ≠ 0 ∨ e = 0) :
    (5*(P.map red).rootMultiplicity z)%25 = (4*(Q.map red).rootMultiplicity z)%25 := by
  obtain ⟨F,hf,he,h₁⟩ := isolate (h.first.map red) z
  obtain ⟨G,hg,hh,h₂⟩ := isolate (h.second.map red) z
  have hx : z^e ≠ 0 := by
    rcases hz with hz|hz
    · exact pow_ne_zero _ hz
    rw [hz,pow_zero]; exact one_ne_zero
  have hc := coprime_linear (A := product e F G) (t := z) (by
    rw [product,eval_mul,eval_pow,eval_X,eval_mul]
    exact mul_ne_zero hx (mul_ne_zero h₁ h₂))
  obtain ⟨_,_,A,B,_,_,_,_,_,_,ha,hb',_,hw,_⟩ := h.split hf hg
    ((monic_X_sub_C z).pow _) ((monic_X_sub_C z).pow _) he hh
    (hc.pow_right.mul_right hc.pow_right)
  have hi := hw.mass hb
  rw [← hw.first.natDegree_map red,← hw.second.natDegree_map red,ha,hb',
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,mul_one,mul_one,Nat.add_zero] at hi
  exact hi

end J2.LogBlock
