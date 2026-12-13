module

public import J2.Good.Dilation
public import J2.Poles.Angle
public import J2.NinetyNine.EightTerminal

/-! # Odd remainders at a direct ninefold terminal of denominator two -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Nine
open Polynomial Good NinetyNine.Eight

variable {K : Type*} [Field K] {A B T U S V Z : Polynomial K} {u J : K}

theorem reflection (h : EndForm 2 3 9 2 A B u J) :
    dilate (-1) A = A ∧ dilate (-1) B = -B := by
  constructor
  · ext j
    rw [coeff_dilate]
    by_cases he : 2 ∣ j
    · obtain ⟨m,rfl⟩ := he; rw [pow_mul,neg_one_sq,one_pow,mul_one]
    rcases le_or_gt j 18 with hj|hj
    · rw [h.first _ hj (by omega),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hj),zero_mul]
  · ext j
    rw [coeff_dilate,coeff_neg]
    by_cases ho : j%2 = 1
    · obtain ⟨m,rfl⟩ : ∃ m, j = 2*m+1 := ⟨j/2,by omega⟩
      rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,mul_neg_one]
    rcases le_or_gt j 27 with hj|hj
    · rw [h.second _ hj (by omega),zero_mul,neg_zero]
    rw [coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj),zero_mul,neg_zero]

theorem odd_division (hA : dilate (-1) A = A) (hB : dilate (-1) B = -B)
    (ha : A.natDegree = 18) (ht : T.degree < 18) (he : B-T = A*S) :
    dilate (-1) S = -S ∧ dilate (-1) T = -T := by
  have hs := congrArg (dilate (-1:K)) he
  rw [map_sub,map_mul,hA,hB] at hs
  have h₁ : A*(dilate (-1) S+S) = -(dilate (-1) T+T) := by linear_combination -hs-he
  have h₂ : Cap T 17 := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    (degree_lt_iff_coeff_zero _ 18).mp ht j hj
  have h₃ : Cap (dilate (-1) T) 17 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_dilate,coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hj),zero_mul]
  have h₄ : Cap (A*(dilate (-1) S+S)) 17 := by
    unfold Cap; rw [h₁,natDegree_neg]; exact h₃.add h₂
  have hz := h₄.zero_factor ha (by decide)
  rw [hz,mul_zero,eq_comm,neg_eq_zero] at h₁
  exact ⟨eq_neg_of_add_eq_zero_left hz,eq_neg_of_add_eq_zero_left h₁⟩

theorem low [CharZero K] (ht : T.degree < 18) (ho : dilate (-1) T = -T) (hv : T.coeff 17 = 0) :
    Cap T 15 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases (show j = 16 ∨ j = 17 ∨ 18 ≤ j by omega) with rfl|rfl|hj
  · have he := congrArg (fun p : Polynomial K => p.coeff 16) ho
    rw [coeff_dilate,coeff_neg] at he
    norm_num at he
    linear_combination he/2
  · exact hv
  exact (degree_lt_iff_coeff_zero _ 18).mp ht _ hj

theorem drop [CharZero K] (h : EndForm 2 3 9 2 A B u J) (hn : J ≠ 0) :
    B^2-A^3 ≠ 0 ∧ Cap (B^2-A^3) 10 := by
  have ha : A.natDegree = 18 := h.da
  have hb : B.natDegree = 27 := h.db
  have hh : (B^2-A^3).natDegree < 54 := by
    have h₀ : (B^2-A^3).natDegree ≤ 54 :=
      (natDegree_sub_le ..).trans (by rw [natDegree_pow,natDegree_pow,ha,hb]; decide)
    apply h₀.lt_of_ne
    intro he
    have h₁ : B.leadingCoeff = u^3 := by rw [← coeff_natDegree,hb]; exact h.leadB
    have h₂ : A.leadingCoeff = u^2 := by rw [← coeff_natDegree,ha]; exact h.leadA
    have hl : (B^2-A^3).coeff 54 ≠ 0 := by
      rw [← he,coeff_natDegree,leadingCoeff_ne_zero]
      intro hz
      rw [hz,natDegree_zero] at he
      contradiction
    apply hl
    have hg : (B^2).coeff 54 = (u^3)^2 := by
      rw [← h₁,← leadingCoeff_pow,← coeff_natDegree,natDegree_pow,hb]
    have hf : (A^3).coeff 54 = (u^2)^3 := by
      rw [← h₂,← leadingCoeff_pow,← coeff_natDegree,natDegree_pow,ha]
    rw [coeff_sub,hg,hf]
    ring
  apply clock_degree (m := 9) ha hb hn _ hh ⟨1,by simp⟩
  have he : 2*A*derivative B-3*derivative A*B = C J := by simpa using h.eqn
  linear_combination he

theorem quotient (h : EndForm 2 3 9 2 A B u J) (ht : T.degree < 18) (he : B-T = A*S) :
    S.natDegree = 9 ∧ Cap T 17 ∧ dilate (-1) T = -T := by
  obtain ⟨hA,hB⟩ := reflection h
  have hl : Cap T 17 := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    (degree_lt_iff_coeff_zero _ 18).mp ht j hj
  refine ⟨?_,hl,(odd_division hA hB h.da ht he).2⟩
  have ha : A.natDegree = 18 := h.da
  have hb : B.natDegree = 27 := h.db
  have hd := natDegree_sub_eq_left_of_natDegree_lt (show T.natDegree < B.natDegree by omega)
  rw [he] at hd
  have hs : S ≠ 0 := by rintro rfl; simp [hb] at hd
  rw [natDegree_mul (by intro h; simp [h] at ha) hs,ha,hb] at hd
  omega

theorem second_division [CharZero K] (h : EndForm 2 3 9 2 A B u J)
    (ht : T.degree < 18) (he : B-T = A*S) (hd : T.natDegree = 17)
    (hv : V.degree < 18) (h₀ : V.coeff 17 = 0) (hh : A ∣ X^2*B-V) :
    ∃ t : K, t ≠ 0 ∧ X^2*T-V = A*(C t*X) ∧ Cap V 15 := by
  have hT := (quotient h ht he).2.2
  obtain ⟨U,hu⟩ := hh
  have he' : X^2*T-V = A*(U-X^2*S) := by linear_combination hu-X^2*he
  obtain ⟨h₁,h₂⟩ := odd_division (reflection h).1
    (by rw [map_mul,map_pow,dilate_X,hT]; simp) h.da hv he'
  have hl := low hv h₂ h₀
  have hg : (X^2*T).natDegree = 19 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (by intro h; simp [h] at hd),
      hd,natDegree_X_pow]
  have h₃ := natDegree_sub_eq_left_of_natDegree_lt (show V.natDegree < (X^2*T).natDegree by omega)
  rw [hg,he'] at h₃
  generalize U-X^2*S = L at he' h₁ h₃
  have ha : A.natDegree = 18 := h.da
  have hne : L ≠ 0 := by rintro rfl; simp at h₃
  rw [natDegree_mul (by intro h; simp [h] at ha) hne,ha] at h₃
  have h₄ : L.coeff 0 = 0 := by
    have h₅ := congrArg (fun p : Polynomial K => p.coeff 0) h₁
    rw [coeff_dilate,coeff_neg,pow_zero,mul_one] at h₅
    linear_combination h₅/2
  have h₅ := eq_X_add_C_of_natDegree_le_one (show L.natDegree ≤ 1 by omega)
  rw [h₄,map_zero,add_zero] at h₅
  refine ⟨L.coeff 1,?_,he'.trans (by rw [← h₅]),hl⟩
  intro hz
  simp [hz,hne] at h₅

end J2.TwoTen.Nine
