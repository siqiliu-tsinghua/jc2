module

public import J2.NinetyNine.Slope
public import J2.Residue.Lead

/-!
# A lower bound on the remainder of the terminal pair of degrees (2m,3m)

The ordinary division B = A S + R must leave a term of degree above
m + l if m ≤ 2l and 3l < 2m, with m ≥ 4. This follows from the degree drop
of B² − λ A³ and three successive comparisons.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.NinetyNine.Eight

variable {K : Type*} [Field K] {A B R S T Z D : Polynomial K} {J : K} {m n : ℕ}

abbrev Cap (p : Polynomial K) (m : ℕ) : Prop := p.natDegree ≤ m

theorem Cap.add (h : Cap A m) (g : Cap B n) : Cap (A+B) (max m n) :=
  (natDegree_add_le _ _).trans (max_le_max h g)

theorem Cap.sub (h : Cap A m) (g : Cap B n) : Cap (A-B) (max m n) :=
  (natDegree_sub_le _ _).trans (max_le_max h g)

theorem Cap.mul (h : Cap A m) (g : Cap B n) : Cap (A*B) (m+n) :=
  natDegree_mul_le.trans (Nat.add_le_add h g)

theorem Cap.pow (h : Cap A m) (n : ℕ) : Cap (A^n) (n*m) := by
  unfold Cap; rw [natDegree_pow]; exact Nat.mul_le_mul_left _ h

theorem Cap.scale (h : Cap A m) (n : ℕ) : Cap ((n:Polynomial K)*A) m := by
  apply natDegree_mul_le.trans
  rw [← C_eq_natCast,natDegree_C,zero_add]
  exact h

theorem Cap.factor (h : Cap (A*B) n) (ha : A.natDegree = m) (hm : 0 < m) :
    Cap B (n-m) := by
  unfold Cap at *
  by_cases hb : B = 0
  · simp [hb]
  rw [natDegree_mul (by intro he; rw [he,natDegree_zero] at ha; omega) hb,ha] at h
  omega

theorem Cap.zero_factor (h : Cap (A*B) n) (ha : A.natDegree = m) (hm : n < m) :
    B = 0 := by
  by_contra hb
  unfold Cap at h
  rw [natDegree_mul (by intro he; rw [he,natDegree_zero] at ha; omega) hb,ha] at h
  omega

variable [CharZero K]

theorem clock_degree (ha : A.natDegree = 2*m) (hb : B.natDegree = 3*m) (hj : J ≠ 0)
    (he : 2*A*derivative B-3*B*derivative A = C J)
    (hz : Z.natDegree < 6*m) (hw : ∃ c : K, Z = B^2-C c*A^3) :
    Z ≠ 0 ∧ Cap Z (m+1) := by
  obtain ⟨c,hc⟩ := hw
  have ht : A*derivative Z-3*Z*derivative A = C J*B := by
    rw [hc,map_sub,derivative_mul,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    linear_combination B*he
  have hn : Z ≠ 0 := by
    intro h₀
    rw [h₀,map_zero,mul_zero,mul_zero,zero_mul,sub_zero] at ht
    exact mul_ne_zero (C_ne_zero.mpr hj) (by intro h; rw [h,natDegree_zero] at hb; omega) ht.symm
  refine ⟨hn,?_⟩
  by_contra! hgt
  have hd : A.natDegree + (derivative Z).natDegree =
      Z.natDegree + (derivative A).natDegree := by rw [natDegree_derivative,natDegree_derivative]; omega
  rw [mul_assoc (3:Polynomial K),← map_ofNat (C : K →+* Polynomial K) 3] at ht
  have h₁ := congrArg (fun p : Polynomial K => p.coeff (A.natDegree+(derivative Z).natDegree)) ht
  simp only [coeff_sub,coeff_C_mul] at h₁
  rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < _ by rw [natDegree_derivative]; omega),
    coeff_mul_degree_add_degree,hd,coeff_mul_degree_add_degree,
    leadingCoeff_derivative,leadingCoeff_derivative,ha] at h₁
  have h₂ : (Z.natDegree:K) = 6*m := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
      (leadingCoeff_ne_zero.mpr (show A ≠ 0 by intro h; rw [h,natDegree_zero] at ha; omega)))
    push_cast at h₁
    linear_combination h₁
  exact hz.ne (by exact_mod_cast h₂)

theorem compare {l : ℕ} (hm : 4 ≤ m) (hu : m ≤ 2*l) (hl : 3*l < 2*m) (ha : A.natDegree = 2*m) (hs : S.natDegree = m)
    (hr : Cap R (m+l))
    (hz : Cap Z (m+1)) (hn : Z ≠ 0) (he : Z = (A*S+R)^2-A^3) : False := by
  let T := A-S^2
  let D := 2*R-S*T
  have hA : Cap A (2*m) := ha.le
  have hS : Cap S m := hs.le
  have hT : Cap T l := by
    have ht : A^2*T = 2*(A*S*R)+R^2-Z := by rw [he]; unfold T; ring
    have hh : Cap (A^2*T) (4*m+l) := by
      rw [ht]
      exact (((((hA.mul hS).mul hr).scale 2).add (hr.pow 2)).sub hz).trans (by omega)
    exact (hh.factor (m := 4*m) (by rw [natDegree_pow,ha]; omega) (by omega)).trans (by omega)
  have hD : Cap D (2*l-m) := by
    have ht : S^3*D = Z+2*(S^2*T^2)+T^3-2*(S*T*R)-R^2 := by
      rw [he]; unfold D T; ring
    have hh : Cap (S^3*D) (2*m+2*l) := by
      rw [ht]
      exact ((((hz.add (((hS.pow 2).mul (hT.pow 2)).scale 2)).add (hT.pow 3)).sub
        (((hS.mul hT).mul hr).scale 2)).sub (hr.pow 2)).trans (by omega)
    exact (hh.factor (m := 3*m) (by rw [natDegree_pow,hs]) (by omega)).trans (by omega)
  have h₀ : S^2*(4*S*D-3*T^2) = 4*Z-6*(D*S*T)-D^2+4*T^3 := by
    rw [he]; unfold D T; ring
  have h₁ : Cap (S^2*(4*S*D-3*T^2)) (3*l) := by
    rw [h₀]
    exact ((((hz.scale 4).sub (((hD.mul hS).mul hT).scale 6)).sub (hD.pow 2)).add ((hT.pow 3).scale 4)).trans (by omega)
  have h₂ := h₁.zero_factor (m := 2*m) (by rw [natDegree_pow,hs]) (by omega)
  have h₃ : T^3 = 8*Z-2*D^2 := by
    linear_combination 2*h₀ - (2*S^2+3*T)*h₂
  have ht : Cap (T^3) (m+1) := by
    rw [h₃]
    exact ((hz.scale 8).sub ((hD.pow 2).scale 2)).trans (by omega)
  unfold Cap at ht
  rw [natDegree_pow] at ht
  by_cases hd : D = 0
  · rw [hd,mul_zero,zero_sub,neg_eq_zero] at h₂
    have ht' := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h₂).resolve_left (by norm_num))
    rw [ht',hd] at h₃
    simp at h₃
    exact hn h₃
  · have he' := congrArg natDegree (sub_eq_zero.mp h₂)
    rw [← map_ofNat (C : K →+* Polynomial K) 4,← map_ofNat (C : K →+* Polynomial K) 3,
      mul_assoc,natDegree_C_mul (by norm_num),natDegree_C_mul (by norm_num),natDegree_pow,
      natDegree_mul (by intro h; rw [h,natDegree_zero] at hs; omega) hd,hs] at he'
    omega

theorem no_short_bound {l : ℕ} (hm : 4 ≤ m) (hu : m ≤ 2*l) (hl : 3*l < 2*m) (ha : A.natDegree = 2*m) (hb : B.natDegree = 3*m) (hj : J ≠ 0)
    (he : 2*A*derivative B-3*B*derivative A = C J)
    (hr : R.natDegree ≤ m+l) (hd : A ∣ B-R) : False := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; omega
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  obtain ⟨S,hs⟩ := hd
  have hS : S.natDegree = m := by
    have hl := natDegree_sub_eq_left_of_natDegree_lt (by omega : R.natDegree < B.natDegree)
    rw [hs] at hl
    have h₁ : S ≠ 0 := by rintro rfl; rw [mul_zero,natDegree_zero] at hl; omega
    rw [natDegree_mul hA h₁,ha] at hl
    omega
  obtain ⟨c,hc⟩ := lower_natDegree (pow_ne_zero 3 hA) (pow_ne_zero 2 hB)
    (by rw [natDegree_pow,natDegree_pow,ha,hb]; omega) (by rw [natDegree_pow,hb]; omega)
  rw [natDegree_pow B,hb] at hc
  have hn : c ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul,sub_zero,natDegree_pow,hb] at hc
    omega
  obtain ⟨hz,h₀⟩ := clock_degree ha hb hj he (by omega : (B^2-C c*A^3).natDegree < 6*m) ⟨c,rfl⟩
  have hc' := C_ne_zero.mpr hn
  have h₁ : Cap ((C c)^2*(B^2-C c*A^3)) (m+1) := by
    rw [← map_pow]; unfold Cap; rw [natDegree_C_mul (pow_ne_zero _ hn)]; exact h₀
  apply compare hm hu hl (A := C c*A) (R := C c*R) (by rw [natDegree_C_mul hn,ha])
    hS (by unfold Cap; rw [natDegree_C_mul hn]; exact hr) h₁ (mul_ne_zero (pow_ne_zero _ hc') hz)
  rw [show B = A*S+R from sub_eq_iff_eq_add.mp hs]
  ring

theorem no_short (hm : 7 ≤ m) (hu : m ≤ 8) (ha : A.natDegree = 2*m) (hb : B.natDegree = 3*m) (hj : J ≠ 0)
    (he : 2*A*derivative B-3*B*derivative A = C J)
    (hr : R.natDegree ≤ m+4) (hd : A ∣ B-R) : False :=
  no_short_bound (l := 4) (by omega) (by omega) (by omega) ha hb hj he hr hd

omit [CharZero K] in
theorem small_degree {r : Polynomial K} {V : Plane K} {c : K} (h : r.degree < 16)
    (he : ∀ j, r.coeff j = entry (Residue.zoom 1 3 V) 24 j*c) (hr : entry V 3 15 = 0) :
    r.natDegree ≤ 12 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hle : 16 ≤ n
  · exact (degree_lt_iff_coeff_zero r 16).mp h n hle
  rw [he]
  interval_cases n
  · rw [Residue.entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
  · rw [Residue.entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
  · rw [show (24:ℕ) = 3*3+1*15 from rfl,Residue.entry_zoom 1 (by decide : 0 < 3),hr,zero_mul]

end J2.NinetyNine.Eight
