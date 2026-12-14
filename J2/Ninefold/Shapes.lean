module

public import J2.Ninefold.Opposite

/-! # The two possible distributions of the nine roots -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m n : K → ℕ} {a b c : K}

theorem counts {m₀ m₁ m₂ n₀ n₁ n₂ : ℕ} {u v : ℤ}
    (hm : m₁+m₂+m₀ ≤ 9) (hn : n₁+n₂+n₀ ≤ 13)
    (h₀ : (11:ℤ) ∣ 2*n₀-3*m₀+1)
    (h₁ : (2:ℤ)*n₁-3*m₁+0 = 11*u) (h₂ : (2:ℤ)*n₂-3*m₂+0 = 11*v)
    (hu : u < 0) (hv : 0 < v) :
    u = -v ∨
    (u = -2 ∧ v = 1 ∧ m₁ = 8 ∧ m₂ = 1 ∧ m₀ = 0) ∨
    (u = -1 ∧ v = 2 ∧ m₁ = 5 ∧ m₂ = 0 ∧ m₀ = 4) := by
  have ha := neg_size (Dvd.intro u h₁.symm) (by omega)
  have hx : u = -2 ∨ u = -1 := by omega
  have hy : v = 1 ∨ v = 2 := by omega
  have hz : 7 ≤ n₂ := by
    by_contra! hl
    interval_cases n₂ <;> omega
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · have hh : 8 ≤ m₁ := by omega
    have ht : 1 ≤ m₂ := by omega
    omega
  · exact Or.inl rfl
  · exact Or.inl rfl
  · have hh : 2 ≤ n₁ := by omega
    have ht : 11 ≤ n₂ := by omega
    omega

theorem Layout.two_terms (h : Layout s m n) (ha : a ∈ s) (hb : b ∈ s)
    (ha' : a ≠ 0) (hb' : b ≠ 0) (hl : w m n a < 0) (hr : 0 < w m n b) :
    term m n a+term m n b = 0 := by
  have hn : a ≠ b := by rintro rfl; omega
  refine Eq.trans ?_ h.moment
  change _ = ∑ i ∈ s, term m n i
  rw [← Finset.add_sum_erase _ _ ha,Finset.sum_eq_single_of_mem b
    (Finset.mem_erase.mpr ⟨hn.symm,hb⟩)]
  intro z hz hzb
  obtain ⟨hza,hz'⟩ := Finset.mem_erase.mp hz
  by_cases hz₀ : z = 0
  · simp [term,hz₀]
  rcases lt_trichotomy (w m n z) 0 with hx|hx|hx
  · exact (hza (h.one_negative hz' ha hz₀ ha' hx hl)).elim
  · simp [term,hx]
  exact (hzb (h.one_positive hz' hb hz₀ hb' hx hr)).elim

variable [CharP K 11]

theorem Layout.shapes (h : Layout s m n) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ((m a = 8 ∧ m b = 1 ∧ m 0 = 0 ∧ b = 2*a) ∨
       (m a = 5 ∧ m b = 0 ∧ m 0 = 4 ∧ a = 2*b)) := by
  obtain ⟨a,ha,b,hb,ha',hb',hl,hr⟩ := h.opposite
  have hab : a ≠ b := by rintro rfl; omega
  have hm := (three_sum m ha hb h.origin hab ha' hb').trans_eq h.first
  have hn := (three_sum n ha hb h.origin hab ha' hb').trans_eq h.second
  have he := h.two_terms ha hb ha' hb' hl hr
  have hz := h.divisible 0 h.origin
  obtain ⟨u,hu⟩ := h.divisible a ha
  obtain ⟨v,hv⟩ := h.divisible b hb
  have hc : ((v:K)) ≠ 0 := by
    have hh := left_ne_zero_of_mul (h.term_ne hb hb' hr.ne')
    change ((weight m n 0 b/11:ℤ):K) ≠ 0 at hh
    simpa [hv] using hh
  simp only [term,w,hu,hv,Int.mul_ediv_cancel_left _ (by decide : (11:ℤ) ≠ 0)] at he
  simp only [w,weight,ite_eq_right ha',ite_eq_right hb',ite_true] at hu hv hz hl hr
  refine ⟨a,ha,b,hb,ha',hb',hab,?_⟩
  rcases counts hm hn hz hu hv (by omega) (by omega) with rfl|⟨rfl,rfl,h₁,h₂,h₃⟩|⟨rfl,rfl,h₁,h₂,h₃⟩
  · rw [Int.cast_neg] at he
    exact (hab (mul_left_cancel₀ hc (by linear_combination -he))).elim
  · refine Or.inl ⟨h₁,h₂,h₃,?_⟩
    push_cast at he
    linear_combination he
  refine Or.inr ⟨h₁,h₂,h₃,?_⟩
  push_cast at he
  linear_combination -he

omit [CharP K 11] in
theorem factors_three (h : Layout s m n) (ha : a ∈ s) (hb : b ∈ s)
    (ha' : a ≠ 0) (hb' : b ≠ 0) (hab : a ≠ b) (hm : m a+m b+m 0 = 9) :
    factors s id m = (1-C a*X)^m a*(1-C b*X)^m b := by
  let t : Finset K := {a,b,0}
  have ht : t ⊆ s := by simp [t,Finset.insert_subset_iff,ha,hb,h.origin]
  have hi (i) (hi : i ∈ s) (hn : i ∉ t) : m i = 0 := by
    have hu : insert i t ⊆ s := Finset.insert_subset hi ht
    have he := (Finset.sum_le_sum_of_subset (f := m) hu).trans_eq h.first
    rw [Finset.sum_insert hn] at he
    simp [t,hab,ha',hb'] at he
    omega
  unfold factors
  rw [← Finset.prod_subset ht (fun i hh hu => by rw [hi i hh hu,pow_zero])]
  simp [t,hab,ha',hb']

def eight (r : K) := (1+C r*X)^8*(1+C (2*r)*X)
def five (r : K) := (1+C (2*r)*X)^5

theorem Layout.form (h : Layout s m n) :
    ∃ r : K, r ≠ 0 ∧ (factors s id m = eight r ∨ factors s id m = five r) := by
  obtain ⟨a,ha,b,hb,ha',hb',hab,ht⟩ := h.shapes
  rcases ht with ⟨h₁,h₂,h₃,rfl⟩|⟨h₁,h₂,h₃,rfl⟩
  · refine ⟨-a,neg_ne_zero.mpr ha',Or.inl ?_⟩
    rw [factors_three h ha hb ha' hb' hab (by omega),h₁,h₂,pow_one]
    simp [eight,sub_eq_add_neg]
  refine ⟨-b,neg_ne_zero.mpr hb',Or.inr ?_⟩
  rw [factors_three h ha hb ha' hb' hab (by omega),h₁,h₂,pow_zero,mul_one]
  simp [five,sub_eq_add_neg]

end J2.Ninefold
