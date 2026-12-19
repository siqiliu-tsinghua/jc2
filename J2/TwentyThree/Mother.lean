module

public import J2.TwentyThree.Cluster

/-! # Nonvanishing of the first derivative after the marked factor is removed -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {H T S : K[X]} {c : ℕ}

theorem normalize_clock (h : Clock 1 4 H S 1) (ht : H = X^23*T) (hz : T.eval 0 ≠ 0)
    (hl : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3)
    (hd : 23 < H.natDegree) :
    let f := C (T.eval 0)⁻¹*T
    ∃ g : K[X], f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧ 4*g.natDegree+4 ≤ H.natDegree ∧
      f.natDegree ≠ 0 ∧ f ∣ g^3 ∧ bracket 1 4 f g = 19*(f-f*g) := by
  have nt : T ≠ 0 := fun e => hz (by rw [e,eval_zero])
  have hs := (h.at_root (z := 0) (by simp [IsRoot,ht])).1
  obtain ⟨G,hg⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero S).trans hs)
  have ng : G ≠ 0 := fun e => h.nonzero (by rw [hg,e,mul_zero])
  have hg' : 4*G.natDegree+4 ≤ H.natDegree := by
    by_contra! he
    have de := h.degree (by omega) (by rw [hg,natDegree_mul X_ne_zero ng,natDegree_X]; omega)
    rw [hg,natDegree_mul X_ne_zero ng,natDegree_X] at de
    omega
  have hv : T ∣ G^3 := by
    apply dvd_of_orders nt
    intro a
    rw [order_pow ng]
    by_cases ha : a = 0
    · subst a
      rw [rootMultiplicity_eq_zero (show ¬ T.IsRoot 0 from hz)]
      omega
    have ho : H.rootMultiplicity a = T.rootMultiplicity a := by
      rw [ht,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 23 X_ne_zero) nt),order_pow X_ne_zero,
        rootMultiplicity_eq_zero (p := X) (by simpa [IsRoot] using ha),mul_zero,zero_add]
    by_cases he : 0 < T.rootMultiplicity a
    · have hp := (rootMultiplicity_pos h.nonzero).mpr
        (h.at_root ((rootMultiplicity_pos h.nz).mp (ho.symm ▸ he))).1
      rw [hg,rootMultiplicity_mul (mul_ne_zero X_ne_zero ng),
        rootMultiplicity_eq_zero (p := X) (by simpa [IsRoot] using ha)] at hp
      have := hl a ha
      omega
    omega
  have he : bracket 1 4 T G + 19*(T*G) = T := by
    have hw := h.eqn
    rw [ht,hg,derivative_mul,derivative_pow,derivative_X,derivative_mul,derivative_X] at hw
    norm_num [map_ofNat] at hw
    norm_num [bracket]
    apply mul_left_cancel₀ (pow_ne_zero 23 (X_ne_zero (R := K)))
    linear_combination hw
  have hg₀ : 19*G.coeff 0 = 1 := by
    have h₀ := congrArg (eval 0) he
    simp only [bracket,eval_sub,eval_add,eval_mul,eval_X,eval_ofNat,zero_mul,mul_zero,
      sub_zero,zero_add] at h₀
    apply mul_left_cancel₀ hz
    rw [coeff_zero_eq_eval_zero]
    linear_combination h₀
  let f := C (T.eval 0)⁻¹*T
  let g := C (19:K)*G
  have hf : f.coeff 0 = 1 := by
    rw [show f = C (T.eval 0)⁻¹*T by rfl,coeff_C_mul,coeff_zero_eq_eval_zero,inv_mul_cancel₀ hz]
  have h₀ : g.coeff 0 = 1 := by unfold g; rwa [coeff_C_mul]
  have df : f.natDegree ≠ 0 := by
    unfold f
    rw [natDegree_C_mul (inv_ne_zero hz)]
    rw [ht,natDegree_X_pow_mul _ nt] at hd
    omega
  have hv' : f ∣ g^3 := by
    have hft : f ∣ T := ⟨C (T.eval 0),by
      unfold f
      rw [mul_right_comm,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]⟩
    unfold g
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (hft.trans hv) _
  have he' : bracket 1 4 f g = 19*(f-f*g) := by
    unfold f g
    simp only [bracket,derivative_C_mul,Nat.cast_one,Nat.cast_ofNat] at he ⊢
    rw [map_ofNat]
    linear_combination 19*C (T.eval 0)⁻¹*he
  exact ⟨g,hf,h₀,by have : g.natDegree ≤ G.natDegree := natDegree_C_mul_le ..; omega,df,hv',he'⟩

theorem first_of_clock (h : Clock 1 4 H S 1) (ht : H = X^23*T) (hz : T.eval 0 ≠ 0)
    (hl : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3)
    (hd : 23 < H.natDegree) (hb : H.natDegree ≤ 32) :
    T.coeff 1 ≠ 0 := by
  obtain ⟨g,hf,h₀,hg,df,hv,he⟩ := normalize_clock h ht hz hl hd
  have hn := clock_first hf h₀ (by omega) df hv he
  intro e
  apply hn
  rw [coeff_C_mul,e,mul_zero]

theorem mother (h : Clock c (4*c) H S 1) (hr : H.rootMultiplicity 0 = 23)
    (hl : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3)
    (hd : 23 < H.natDegree) (hb : H.natDegree ≤ 32) :
    H.coeff 24 ≠ 0 := by
  have hw : Clock 1 4 H (C (c:K)*S) 1 := by
    refine ⟨by decide,by decide,h.nz,h.source,?_⟩
    have he := h.eqn
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    rw [derivative_C_mul,C_eq_natCast,Nat.cast_one,Nat.cast_ofNat]
    linear_combination he
  obtain ⟨T,ht,hz⟩ := order_factor h.nz 0
  rw [map_zero,sub_zero,hr] at ht
  rw [ht,show 24 = 1+23 by rfl,coeff_X_pow_mul]
  exact first_of_clock hw ht hz hl hd hb

end J2.TwentyThree
