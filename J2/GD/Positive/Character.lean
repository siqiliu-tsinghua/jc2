module

public import J2.GD.Positive.Roots

/-! # Rotation of the polynomial part and the clock (241) -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n D p d e : ℕ} {f g S : Polynomial K} {c : K}

/-- A polynomial supported in one residue class, including the zero polynomial. -/
def Supported (p d : ℕ) (f : Polynomial K) : Prop :=
  ∀ i, f.coeff i ≠ 0 → i ≡ d [MOD p]

theorem theta_sum (m n : ℕ) (f g : Polynomial K) (i : ℕ) :
    (theta m n f g).coeff i =
      ∑ j ∈ Finset.range (i+1), ((m:K)*j - n*((i-j:ℕ):K))*f.coeff j*g.coeff (i-j) := by
  rw [theta_coeff,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => (radial f).coeff j*g.coeff k),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*(radial g).coeff k),
    Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [radial_coeff,radial_coeff]
  ring

theorem Supported.theta (hf : Supported p d f) (hg : Supported p e g) (m n : ℕ) :
    Supported p (d+e) (GD.theta m n f g) := by
  intro i hi
  by_contra hn
  apply hi
  rw [theta_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  by_cases hz : f.coeff j = 0
  · rw [hz,mul_zero,zero_mul]
  by_cases hw : g.coeff (i-j) = 0
  · rw [hw,mul_zero]
  exact (hn (he ▸ (hf j hz).add (hg _ hw))).elim

theorem Supported.centered (hf : Supported p f.natDegree f) (hp : 1 < p)
    (hd : 0 < f.natDegree) : Centered f := by
  by_contra hz
  have hh := (Nat.modEq_iff_dvd' (Nat.sub_le f.natDegree 1)).mp (hf _ hz)
  rw [show f.natDegree-(f.natDegree-1) = 1 by omega] at hh
  exact hp.ne' (Nat.eq_one_of_dvd_one hh)

variable [CharZero K]

theorem Part.character (h : Part m n D f g) (hf : Supported p f.natDegree f) :
    Supported p D g := by
  intro i
  induction ht : D-i using Nat.strong_induction_on generalizing i with
  | h t ih =>
    intro hi
    have hle := (le_natDegree_of_ne_zero hi).trans_eq h.degree
    rcases hle.eq_or_lt with rfl|hl
    · exact Nat.ModEq.refl _
    by_contra hn
    have hh := coeff_eq_zero_of_natDegree_lt (h.low.trans_le (Nat.le_add_right _ i))
    rw [theta_sum,Finset.sum_eq_single_of_mem f.natDegree (by simp)] at hh
    · rw [Nat.add_sub_cancel_left,coeff_natDegree,← Nat.cast_mul,← Nat.cast_mul,h.ratio] at hh
      have h₀ := (Nat.mul_lt_mul_of_pos_left hl h.den).ne'
      have h₁ : f ≠ 0 := by
        have := h.low; intro hz; rw [hz,natDegree_zero] at this; omega
      exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h₀))
        (leadingCoeff_ne_zero.mpr h₁)) hi) hh
    intro j _ hj
    by_cases hz : f.coeff j = 0
    · rw [hz,mul_zero,zero_mul]
    have hlt := (le_natDegree_of_ne_zero hz).lt_of_ne hj
    by_cases hw : g.coeff (f.natDegree+i-j) = 0
    · rw [hw,mul_zero]
    have hw' := ih (D-(f.natDegree+i-j)) (by omega) _ rfl hw
    have he := (hf j hz).add hw'
    rw [Nat.add_sub_of_le (by omega)] at he
    exact (hn (Nat.ModEq.add_left_cancel' _ he)).elim

theorem Part.rotation (h : Part m n D f g) (he : Clock m n f S c)
    (hp : 1 < p) (hf : Supported p f.natDegree f)
    (hn : ∃ i < f.natDegree, f.coeff i ≠ 0) (hD : 1 < D) :
    ∃ k : ℕ, 0 < k ∧ D = 1+p*k := by
  obtain ⟨i,hi,hi'⟩ := hn
  obtain ⟨a,ha,ha'⟩ := h.scalar hD he.source
  obtain ⟨b,hb⟩ := (h.criterion (hf.centered hp (by omega)) he.pos he.source ha').mp ⟨S,he⟩
  have ht : (theta m n f g).coeff (i+1) ≠ 0 := by
    intro hz
    have hu := congrArg (fun t : Polynomial K => t.coeff (i+1)) hb
    simp only [coeff_C_mul,hz,mul_zero,coeff_neg,defect,coeff_X_mul,coeff_sub,
      radial_coeff,coeff_natCast_mul,← sub_mul] at hu
    have hm := he.pos
    have hv : (i:K) ≠ f.natDegree := by exact_mod_cast hi.ne
    exact (mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr hm.ne'))
      (mul_ne_zero (sub_ne_zero.mpr hv) hi')) (neg_eq_zero.mp hu.symm)
  have ht' := (hf.theta (h.character hf) m n) _ ht
  have hh := Nat.ModEq.add_left_cancel' f.natDegree
    (((hf i hi').symm.add (Nat.ModEq.refl 1)).trans ht')
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hD.le).mp hh
  exact ⟨k,by by_contra! h₀; rw [show k = 0 by omega,mul_zero] at hk; omega,by omega⟩

omit [CharZero K] in
theorem Supported.factor (hp : 0 < p) (hf : Supported p 1 f) (hp' : 1 < p) :
    ∃ L, f = X*expand K p L := by
  refine ⟨contract p (divX f),?_⟩
  ext i
  cases i with
  | zero =>
    rw [coeff_X_mul_zero]
    by_contra hne
    have hh := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp (hf _ hne)
    exact hp'.ne' (Nat.eq_one_of_dvd_one hh)
  | succ i =>
    rw [coeff_X_mul,coeff_expand hp,coeff_contract hp.ne']
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd,coeff_divX]
    by_contra hne
    exact hd (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1
      (show i+1 ≡ 0+1 [MOD p] from hf _ hne)))

end J2.GD
