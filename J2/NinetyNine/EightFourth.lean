module

public import J2.NinetyNine.EightOrder

/-!
# The fourth-power relation after the cubic reduction

After removing the light factors, the remainder is a square modulo X⁴.
For a single light root this already gives a contradiction.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open Polynomial Double.Cubic

variable {K : Type*} [Field K] [CharZero K] {S T L : Plane K} {α J c d : K}
  {G f U R L₀ H : Polynomial K} {F : Family K}

theorem Small.fourth_power (h : Small S T L F J G)
    (h₂ : rem2 (slice S 1) (slice T 2) (slice T 1) (slice T 0) = 0)
    (h₁ : rem1 (slice S 1) (slice S 0) (slice T 2) (slice T 1) (slice T 0) = 0) :
    ∃ d : K, (slice T 2)^3-3*rem0 (slice S 0) (slice T 2) (slice T 1) (slice T 0) =
      C d*s F^4 := by
  let p := (slice T 2)^3-3*rem0 (slice S 0) (slice T 2) (slice T 1) (slice T 0)
  by_cases hn : p = 0
  · exact ⟨0,by rw [map_zero,zero_mul]; exact hn⟩
  have he := h.row 2
  rw [← h.toBase.r2] at h₂
  rw [← h.toBase.r1] at h₁
  rw [(bound_moveY _).slice_zero (by decide),h.toBase.second _ h₂ h₁,
    h.toBase.second _ h₂ h₁] at he
  have ht : ode F 12 p = 0 := by
    unfold ode p
    norm_num [eulerOp] at he
    norm_num [M,N,D] at he ⊢
    linear_combination he
  obtain ⟨k,d,hk,hd⟩ := resonance ht hn
  exact ⟨d,by rw [show 4 = k by omega]; exact hd⟩

theorem no_quartic (hc : c ≠ 0) (h : 3*f^2 = C c*(X-C α) - C d*X^4) : False := by
  have hd := congrArg natDegree h
  rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow] at hd
  have he := hd.le.trans (natDegree_sub_le _ _)
  rw [natDegree_C_mul hc,natDegree_X_sub_C] at he
  have hh := natDegree_mul_le (p := C d) (q := (X:Polynomial K)^4)
  rw [natDegree_X_pow,natDegree_C] at hh
  have ht : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) h
  have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) h
  have h₃ := congrArg (fun p : Polynomial K => p.coeff 3) h
  have sqc (n : ℕ) : (f^2).coeff n =
      ∑ j ∈ Finset.range (n+1), f.coeff j*f.coeff (n-j) := by
    rw [sq,coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*f.coeff j) n
  norm_num [coeff_ofNat_mul,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,sqc,
    Finset.sum_range_succ,ht] at h₁ h₂ h₃
  have hn : f.coeff 1 ≠ 0 := fun hz => hc (by simpa [hz] using h₁.symm)
  have hz : f.coeff 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) hn)
    linear_combination h₃
  rw [hz] at h₂
  exact hn (by simpa using h₂)

omit [CharZero K] in
theorem small_dvd (hl : L₀ ≠ 0) (hd : L₀.natDegree ≤ 1) (h : F.poly^7 = U*L₀) :
    L₀ ∣ F.poly := by
  rcases hd.eq_or_lt with he|he
  · apply (prime_of_degree_eq_one (by rw [degree_eq_natDegree hl,he]; rfl)).dvd_of_dvd_pow
      (n := 7)
    rw [h]
    exact dvd_mul_left _ _
  · obtain ⟨a,ha⟩ := natDegree_eq_zero.mp (show L₀.natDegree = 0 by omega)
    have hn := C_ne_zero.mp (ha ▸ hl : C a ≠ 0)
    rw [← ha]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)).dvd

theorem fourth_factor (hl : L₀ ≠ 0) (hd : L₀ ∣ F.poly) (h : F.poly^7 = U*L₀)
    (hr : 4*R = (U*f)^2) (he : U^3-3*R = C d*s F^4) :
    ∃ H p, F.poly = L₀*H ∧ 3*p^2 = 4*H-C (4*d)*X^4*L₀^2 := by
  obtain ⟨H,hH⟩ := hd
  have h₁ : 3*f^2 = F.poly^6*(4*H-C (4*d)*X^4*L₀^2) := by
    have hw : 4*(U*L₀)^3-3*((U*L₀)*f)^2*L₀ = C (4*d)*s F^4*L₀^3 := by
      rw [map_mul,map_ofNat]
      linear_combination L₀^3*(4*he+3*hr)
    rw [← h,s] at hw
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 14 F.ne) hl)
    linear_combination -hw + 4*F.poly^20*hH
  have h₂ : (F.poly^3)^2 ∣ f^2 := by
    refine ⟨C (3:K)⁻¹*(4*H-C (4*d)*X^4*L₀^2),?_⟩
    have hh : C (3:K)⁻¹*3 = 1 := by
      rw [← map_ofNat (C : K →+* Polynomial K),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
    linear_combination C (3:K)⁻¹*h₁ - f^2*hh
  obtain ⟨p,hp⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h₂
  refine ⟨H,p,hH,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 6 F.ne)
  rw [hp] at h₁
  linear_combination h₁

theorem fourth_divide (hl : L₀ ≠ 0) (hd : L₀.natDegree ≤ 1) (h : F.poly^7 = U*L₀)
    (hr : 4*R = (U*f)^2) (he : U^3-3*R = C d*s F^4) :
    ∃ H p, F.poly = L₀*H ∧ 3*p^2 = 4*H-C (4*d)*X^4*L₀^2 :=
  fourth_factor hl (small_dvd hl hd h) h hr he

theorem Small.relation [IsAlgClosed K] (h : Small S T L F J G) (hF : F.Simple)
    (hf : 0 < F.poly.natDegree) (hs : 3*F.step < 2*F.poly.natDegree+31) (hj : J ≠ 0) :
    ∃ (L' G' H p : Polynomial K) (d : K),
      L' ≠ 0 ∧ G' ≠ 0 ∧ F.poly = L'*H ∧ 3*p^2 = 4*H-C d*X^4*L'^2 ∧
      C J = -3*aux F.poly G' ∧ F.poly.natDegree+3*G'.natDegree = 13 ∧
      F.poly.natDegree+G'.natDegree+3*L'.natDegree ≤ F.step := by
  obtain ⟨h₂,h₁,he⟩ := h.compare
  have hu : slice T 2 ≠ 0 := by
    intro hz
    simp [hz,ode,hj,F.ne] at he
  obtain ⟨d,hd⟩ := h.fourth_power h₂ h₁
  obtain ⟨t,hv,ht,_,hr⟩ := Double.Cubic.factor hu h₂ h₁
  rw [hv,← mul_assoc (slice T 2^2),← pow_succ] at he
  have hdeg := cubic_degree (m := F.step)
    (h.level.slice_degree (by rw [dir_one]; push_cast; omega))
    (h.level.slice_degree (by rw [dir_one]; push_cast; omega)) ht
  obtain ⟨L',G',hl,hg,hL,hh,hG,hb⟩ := degree_budget hF hf hj he hdeg
  obtain ⟨H,p,hH,hp⟩ := fourth_divide hl (by omega) hL hr hd
  exact ⟨L',G',H,p,4*d,hl,hg,hH,hp,hh,hG,hb⟩

theorem no_fourth (hl : L₀ ≠ 0) (hd : L₀.natDegree = 0)
    (h : X-C α = L₀*H) (hr : 3*f^2 = 4*H-C d*X^4*L₀^2) : False := by
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hd
  have hn := C_ne_zero.mp (ha ▸ hl : C a ≠ 0)
  rw [← ha] at h hr
  apply no_quartic (α := α) (c := 4*a⁻¹) (d := d*a^2) (f := f)
    (mul_ne_zero (by norm_num) (inv_ne_zero hn))
  rw [h,map_mul,map_mul,map_ofNat,map_pow,← mul_assoc, mul_assoc 4 (C a⁻¹),← map_mul,
    inv_mul_cancel₀ hn,map_one,mul_one]
  linear_combination hr

end J2.NinetyNine.Eight
