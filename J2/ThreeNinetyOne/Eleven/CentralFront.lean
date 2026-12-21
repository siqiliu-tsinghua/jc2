module

public import J2.ThreeNinetyOne.Eleven.CentralMatrix

/-! # Interpretation of the first four columns in the central case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable {x l : K} {D A B M : ℤ} [CharZero K] [CharP (ResidueField O) 7]

theorem reduce_value (hD : D ≠ 0) (hd : D ∣ 49)
    (ht : centralTest D A n) (hx : Red O ((49:K)⁻¹*(x-(A:K))) 0) :
    Red O ((D:K)⁻¹*x) (n:ResidueField O) := by
  obtain ⟨r,hr⟩ := hd
  obtain ⟨s,hs⟩ := ht
  have he := ((Red.int O r).mul hx).add ((Red.nat O n).add
    ((red_mod O 7).mul (Red.int O s)))
  norm_num at he
  have hv := congrArg (Int.cast : ℤ → K) hr
  have hu := congrArg (Int.cast : ℤ → K) hs
  push_cast at hu hv
  have hn : (D:K) ≠ 0 := by exact_mod_cast hD
  convert he using 1
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn,mul_add,← mul_assoc,← hv]
  field_simp
  linear_combination hu

theorem reduce_linear (hD : D ≠ 0) (hd : D ∣ 49)
    (ht : centralTest D A n) (h₁ : D ∣ 7*B) (h₂ : D ∣ 7*M)
    (hb : Red O b 0) (hc : Red O c 0)
    (hx : Red O ((49:K)⁻¹*(x-((A:K)+7*((B:K)*b+(M:K)*c)))) 0) :
    Red O ((D:K)⁻¹*x) (n:ResidueField O) := by
  obtain ⟨r,hr⟩ := h₁
  obtain ⟨s,hs⟩ := h₂
  have hm := (reduce_value (x:=x-7*((B:K)*b+(M:K)*c)) hD hd ht
    (by rwa [sub_sub,add_comm _ (A:K)])).add (((Red.int O r).mul hb).add ((Red.int O s).mul hc))
  rw [mul_zero,mul_zero,add_zero,add_zero] at hm
  have hv := congrArg (Int.cast : ℤ → K) hr
  have hu := congrArg (Int.cast : ℤ → K) hs
  push_cast at hu hv
  have hn : (D:K) ≠ 0 := by exact_mod_cast hD
  convert hm using 1
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn,mul_add,mul_inv_cancel_left₀ hn]
  linear_combination b*hv+c*hu

omit [CharP (ResidueField O) 7] in
theorem factor_modulus (i j : ℕ) :
    ((modulus i*modulus j:ℤ):K)⁻¹ = factor (7:K)⁻¹ i*factor 7⁻¹ j ∧
      modulus i*modulus j ≠ 0 ∧ modulus i*modulus j ∣ 49 := by
  unfold modulus factor
  split_ifs <;> norm_num

omit [CharZero K] [CharP (ResidueField O) 7] in
theorem front_error {i j : ℕ}
    (hr : ∀ k < 49, Red O ((49:K)⁻¹*(h.coeff k-((value 1921 k:K)+
      7*((leftCoeff 1921 k:K)*b+(rightCoeff 1921 k:K)*c)))) 0)
    (hi : i < 5) :
    Red O ((49:K)⁻¹*(front h i j-((linearValue (value 1921) i j:K)+
      7*((linearValue (leftCoeff 1921) i j:K)*b+(linearValue (rightCoeff 1921) i j:K)*c)))) 0 := by
  let m := coeffs i j
  have ht := (((Red.int O m.1).mul (hr (i+2) (by omega))).add
    ((Red.int O m.2.1).mul (hr (i+1) (by omega)))).add ((Red.int O m.2.2).mul (hr i (by omega)))
  simp only [mul_zero,add_zero] at ht
  convert ht using 1
  simp only [front,linearValue,m,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem central_columns
    (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1)
    (hg : Agree 49 (h^5) g) (hg' : RedPoly O g (L 1^3))
    (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0)
    (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < 4) :
    Red O (factor 7⁻¹ i*factor 7⁻¹ j*front h i j) (centralY i j:ResidueField O) := by
  obtain ⟨he,hn,hd⟩ := factor_modulus (K:=K) i j
  obtain ⟨ht,h₁,h₂⟩ := central_front _ (Finset.mem_range.mpr hi) _ (Finset.mem_range.mpr hj)
  rw [← he]
  exact reduce_linear hn hd ht h₁ h₂ hb hc
    (front_error (fun _ => low_read hh h₀ hg hg' hb hc hr) hi)

end DoublePlus

end J2.ThreeNinetyOne.Eleven
