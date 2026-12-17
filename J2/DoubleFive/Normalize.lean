module

public import J2.DoubleFive.Lead

/-! # Three rational cases and a sextic for the remaining leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def origin : Book := [(g6,1,[]),(b9,1,[]),(c12,1,[]),(d15,1,[(1,1)])]

def point (n : ℕ) : Book := [(g6,1,[(1,1)]),(b9,1,[]),(c12,5,[(1,n)]),(d15,1,[])]

def curve : Book := [(g6,1,[(1,1)]),
  (c12,285,[(1,87),(b9*b9,50),(b9*b9*b9*b9,-300)]),
  (d15,285,[(b9,27),(b9*b9*b9,-50),(b9*b9*b9*b9*b9,300)])]

def sextic : Check.Sum :=
  [(1,-63),(b9*b9,-1260),(b9*b9*b9*b9,700),(b9*b9*b9*b9*b9*b9,3000)]

def Cases (σ : ℕ → K) :=
  Holds σ origin ∨ Holds σ (point 1) ∨ Holds σ (point 3) ∨
    Holds σ curve ∧ eval σ sextic = 0

theorem exact_origin (h : Exact σ) (hg : value σ g6 = 0) (hd : value σ d15 = 1) :
    Cases σ := by
  have ha := h.angle
  rw [hg] at ha
  obtain ⟨hb,hc,_⟩ := ha.vanish
  left
  simp [Holds,origin,eval_form,eval,hg,hb,hc,hd,value_one]

theorem exact_normal (h : Exact σ) (hg : value σ g6 = 1) : Cases σ := by
  have ha := h.angle
  rw [hg] at ha
  rcases ha.one with ⟨hb,hd,he⟩|he
  · have hh (n : ℕ) (hn : 5*value σ c12 = n) : Holds σ (point n) := by
      simp [Holds,point,eval_form,eval,hg,hb,hd,value_one,hn]
    rcases he with he|he
    · exact .inr (.inl (hh 1 (by simpa using he)))
    exact .inr (.inr (.inl (hh 3 (by simpa using he))))
  refine .inr (.inr (.inr ⟨?_,?_⟩))
  · simp only [Holds,curve,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,eval_form,eval,value_one,value_mul,hg]
    push_cast
    refine ⟨by ring,?_,?_⟩
    · linear_combination -he.c
    linear_combination -57*he.d + value σ b9*he.c
  · simp only [sextic,eval,value_one,value_mul]
    push_cast
    linear_combination he.h

variable [IsAlgClosed K] {p q : ℕ × ℕ → K} {a b d j : K}

omit [CharZero K] in
theorem normalize_unit {x : K} (hx : x ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ u : K, u ≠ 0 ∧ x*u^n = 1 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hn
  refine ⟨u,fun he => inv_ne_zero hx (hu.symm.trans ?_),by rw [hu,mul_inv_cancel₀ hx]⟩
  rw [he,zero_pow hn.ne']

theorem normalized (h : Realized p q a b d j) : ∃ σ : ℕ → K, Exact σ ∧ Cases σ := by
  by_cases hg : p (6,7) = 0
  · have ha := lead h
    rw [hg] at ha
    obtain ⟨u,hu,he⟩ := normalize_unit ha.vanish.2.2 15 (by decide)
    have ht := exact_of (h.scale hu)
    refine ⟨_,ht,exact_origin ht ?_ ?_⟩
    · simp (disch := decide) only [g6,read_tag]
      simp [stretch,hg]
    · simp (disch := decide) only [d15,read_tag]
      exact he
  obtain ⟨u,hu,he⟩ := normalize_unit hg 6 (by decide)
  have ht := exact_of (h.scale hu)
  refine ⟨_,ht,exact_normal ht ?_⟩
  simp (disch := decide) only [g6,read_tag]
  exact he

end Code

end J2.DoubleFive
