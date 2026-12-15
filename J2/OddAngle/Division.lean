module

public import J2.Good.Dilation
public import J2.Poles.Angle
public import J2.NinetyNine.EightTerminal
public import J2.GD.TerminalGap

/-! # Odd quotients and the first two remainders at a half-integral terminal -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial Good NinetyNine.Eight

variable {K : Type*} [Field K] {A B T U S V Z : Polynomial K} {u J : K} {m : ℕ}

theorem reflection (ho : m%2 = 1) (h : EndForm 2 3 m 2 A B u J) :
    dilate (-1) A = A ∧ dilate (-1) B = -B := by
  constructor
  · ext j
    rw [coeff_dilate]
    by_cases he : 2 ∣ j
    · obtain ⟨k,rfl⟩ := he; rw [pow_mul,neg_one_sq,one_pow,mul_one]
    rcases le_or_gt j (2*m) with hj|hj
    · rw [h.first _ hj (by omega),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hj),zero_mul]
  · ext j
    rw [coeff_dilate,coeff_neg]
    by_cases ho : j%2 = 1
    · obtain ⟨k,rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2,by omega⟩
      rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,mul_neg_one]
    rcases le_or_gt j (3*m) with hj|hj
    · rw [h.second _ hj (by omega),zero_mul,neg_zero]
    rw [coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj),zero_mul,neg_zero]

theorem odd_division (hm : 0 < m) (hA : dilate (-1) A = A) (hB : dilate (-1) B = -B)
    (ha : A.natDegree = (2*m)) (ht : T.degree < (2*m)) (he : B-T = A*S) :
    dilate (-1) S = -S ∧ dilate (-1) T = -T := by
  have hs := congrArg (dilate (-1:K)) he
  rw [map_sub,map_mul,hA,hB] at hs
  have h₁ : A*(dilate (-1) S+S) = -(dilate (-1) T+T) := by linear_combination -hs-he
  have h₂ : Cap T (2*m-1) := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    (degree_lt_iff_coeff_zero _ (2*m)).mp ht j (by omega)
  have h₃ : Cap (dilate (-1) T) (2*m-1) := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_dilate,coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hj),zero_mul]
  have h₄ : Cap (A*(dilate (-1) S+S)) (2*m-1) := by
    unfold Cap; rw [h₁,natDegree_neg]; exact (h₃.add h₂).trans (by omega)
  have hz := h₄.zero_factor ha (by omega)
  rw [hz,mul_zero,eq_comm,neg_eq_zero] at h₁
  exact ⟨eq_neg_of_add_eq_zero_left hz,eq_neg_of_add_eq_zero_left h₁⟩

theorem odd_zero [CharZero K] (ho : dilate (-1) T = -T) : T.eval 0 = 0 := by
  have he := congrArg (fun p : Polynomial K => p.eval 0) ho
  simp [dilate] at he
  linear_combination he/2

theorem low [CharZero K] (hm : 2 ≤ m) (ht : T.degree < 2*m)
    (ho : dilate (-1) T = -T) (hv : T.coeff (2*m-1) = 0) : Cap T (2*m-3) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases (show j = 2*(m-1) ∨ j = 2*m-1 ∨ 2*m ≤ j by omega) with rfl|rfl|hj
  · have he := congrArg (fun p : Polynomial K => p.coeff (2*(m-1))) ho
    rw [coeff_dilate,coeff_neg,pow_mul,neg_one_sq,one_pow,mul_one] at he
    linear_combination he/2
  · exact hv
  exact (degree_lt_iff_coeff_zero _ (2*m)).mp ht _ hj

theorem quotient (ho : m%2 = 1) (h : EndForm 2 3 m 2 A B u J) (ht : T.degree < (2*m)) (he : B-T = A*S) :
    S.natDegree = m ∧ Cap T (2*m-1) ∧ dilate (-1) T = -T := by
  obtain ⟨hA,hB⟩ := reflection ho h
  have hl : Cap T (2*m-1) := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    (degree_lt_iff_coeff_zero _ (2*m)).mp ht j (by omega)
  refine ⟨?_,hl,(odd_division (by omega) hA hB h.da ht he).2⟩
  have ha : A.natDegree = (2*m) := h.da
  have hb : B.natDegree = (3*m) := h.db
  have hd := natDegree_sub_eq_left_of_natDegree_lt (show T.natDegree < B.natDegree by omega)
  rw [he] at hd
  have hs : S ≠ 0 := by rintro rfl; simp [hb] at hd; omega
  rw [natDegree_mul (by intro h; simp [h] at ha; omega) hs,ha,hb] at hd
  omega

theorem second_division [CharZero K] (hm : 2 ≤ m) (ho : m%2 = 1) (h : EndForm 2 3 m 2 A B u J)
    (ht : T.degree < (2*m)) (he : B-T = A*S) (hd : T.natDegree = (2*m-1))
    (hv : V.degree < (2*m)) (h₀ : V.coeff (2*m-1) = 0) (hh : A ∣ X^2*B-V) :
    ∃ t : K, t ≠ 0 ∧ X^2*T-V = A*(C t*X) ∧ Cap V (2*m-3) := by
  have hT := (quotient ho h ht he).2.2
  obtain ⟨U,hu⟩ := hh
  have he' : X^2*T-V = A*(U-X^2*S) := by linear_combination hu-X^2*he
  obtain ⟨h₁,h₂⟩ := odd_division (by omega) (reflection ho h).1
    (by rw [map_mul,map_pow,dilate_X,hT]; simp) h.da hv he'
  have hl := low hm hv h₂ h₀
  have hg : (X^2*T).natDegree = (2*m+1) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (by intro h; simp [h] at hd; omega),
      hd,natDegree_X_pow]
    omega
  have h₃ := natDegree_sub_eq_left_of_natDegree_lt (show V.natDegree < (X^2*T).natDegree by omega)
  rw [hg,he'] at h₃
  generalize U-X^2*S = L at he' h₁ h₃
  have ha : A.natDegree = (2*m) := h.da
  have hne : L ≠ 0 := by rintro rfl; simp at h₃
  rw [natDegree_mul (by intro h; simp [h] at ha; omega) hne,ha] at h₃
  have h₄ : L.coeff 0 = 0 := by
    have h₅ := congrArg (fun p : Polynomial K => p.coeff 0) h₁
    rw [coeff_dilate,coeff_neg,pow_zero,mul_one] at h₅
    linear_combination h₅/2
  have h₅ := eq_X_add_C_of_natDegree_le_one (show L.natDegree ≤ 1 by omega)
  rw [h₄,map_zero,add_zero] at h₅
  refine ⟨L.coeff 1,?_,he'.trans (by rw [← h₅]),hl⟩
  intro hz
  simp [hz,hne] at h₅

end J2.OddAngle
