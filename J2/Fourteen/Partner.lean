module

public import J2.Fourteen.Stem

/-! # The companion polynomial and the normalized source in each residue class -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good GD

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

variable {F G W : R[X]}

def error (F G : R[X]) := -(F^5-G^4).coeff 25

theorem error_map {S : Type*} [CommRing S] (φ : R →+* S) :
    error (F.map φ) (G.map φ) = φ (error F G) := by
  simp only [error,map_neg,← coeff_map,Polynomial.map_sub,Polynomial.map_pow]

theorem Stem.origins (h : Stem F G W) : F.coeff 0 = 1 ∧ G.coeff 0 = 1 := by
  rw [← h.fourth.coeff (by decide),← h.fifth.coeff (by decide)]
  simp only [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero W,h.unit,one_pow,and_self]

theorem Stem.powers (h : Stem F G W) : Agree 25 (G^4) (F^5) := by
  have ht := h.fifth.symm.pow 4
  rw [show (W^5)^4 = (W^4)^5 by ring] at ht
  exact ht.trans (h.fourth.pow 5)

variable [CharP K 5]

theorem Stem.partner {H L : K[X]} (h : Stem f g l) (hu : H.eval 0 = 1)
    (hd : H.natDegree ≤ 14) (hl : L.eval 0 = 1)
    (he : f^5-H^4 = C t*(X^25*L)) :
    g = H ∧ error f g = -t := by
  have ht : Agree 25 (f^5) (H^4) := by rw [Agree,he]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  obtain ⟨u,hu',hh⟩ := power_diff (by rw [← coeff_zero_eq_eval_zero,h.origins.2] : g.eval 0 = 1) hu 4
  have hn : u.eval 0 ≠ 0 := by
    rw [hu']
    exact natCast_nonzero (K := K) (p := 5) (by decide : 0 < 4) (by decide)
  have heq : Agree 25 g H := (xpow_cancel hn).mp (by rw [← hh]; exact h.powers.trans ht)
  have hg : g = H := by
    ext i
    rcases lt_or_ge i 25 with hi|hi
    · exact heq.coeff hi
    rw [coeff_eq_zero_of_natDegree_lt (h.degree₂.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
  exact ⟨hg,by rw [error,hg,he,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero,hl,mul_one]⟩

theorem Stem.first (h : Stem (sparse 1 t) g l) : g = 1 ∧ error (sparse 1 t) g = -1 := by
  refine h.partner (H := 1) (L := 1+C (t^5)*X^25) (by simp) (by simp) (by simp) ?_
  rw [sparse_pow,one_pow,one_pow,map_one]; ring

theorem Stem.second (h : Stem ((1+X)^4*bar t) g l) :
    g = bar 1 ∧ error ((1+X)^4*bar t) g = -(t^5) := by
  refine h.partner (H := bar 1) (L := bar 1^4) (by simp [bar]) ((bar_le _).trans (by decide))
    (by simp [bar]) ?_
  rw [mul_pow,bar_pow,← pow_mul,mul_comm 4 5,pow_mul,add_pow_char _ _ 5,one_pow,
    show 1+(X:K[X])^5 = bar 1 by simp [bar]]
  ring

theorem Stem.third (h : Stem ((1+X)^3*bar t) g l) :
    g = bar 1^2 ∧ error ((1+X)^3*bar t) g = -(t^5-1) := by
  refine h.partner (H := bar 1^2) (L := bar 1^3) (by simp [bar]) (by
    rw [natDegree_pow]; exact (Nat.mul_le_mul_left _ (bar_le _)).trans (by decide))
    (by simp [bar]) ?_
  rw [mul_pow,bar_pow,← pow_mul,mul_comm 3 5,pow_mul,add_pow_char _ _ 5,one_pow,
    show 1+(X:K[X])^5 = bar 1 by simp [bar],
    show (bar (1:K)^2)^4 = bar 1^3*(1+X^25) by
      rw [← pow_mul,show 2*4 = 3+5 by decide,pow_add,bar_pow,one_pow,map_one,one_mul],
    map_sub,map_one]
  ring

theorem Mark.unit (h : Mark f) (hs : Stem f g l) : error f g ≠ 0 := by
  have h₂ : (2:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  have h₃ : (3:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 3) (by decide)
  cases h with
  | first t ht hf =>
    subst f
    rw [hs.first.2]; simp
  | second t ht hf =>
    subst f
    rw [hs.second.2]
    rcases ht with rfl|rfl
    · simp
    exact neg_ne_zero.mpr (pow_ne_zero _ h₃)
  | third t ht hf =>
    subst f
    rw [hs.third.2]
    rcases ht with rfl|rfl
    · simp
    intro he
    apply h₂
    linear_combination -he-48*five K

end J2.Fourteen
