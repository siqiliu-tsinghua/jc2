module

public import J2.FourHundred.FifteenThreeSmall

/-! # The fifth and sixth principal minors are incompatible -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Hankel Minors
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ} {α β : K[X]} {D : Plane K}
  {M : ℕ → K[X]} {c : ℕ → ℕ → ℕ → K}

def row5 : Fin 5 → ℕ := ![11,12,13,15,12]

theorem Test.det5 (s : Test α β c) (h : Prices c) :
    (leading c extra row5 row5).det = 0 := by
  refine s.singular (d:=4) (n:=126) (by decide) extra row5 row5
    (by decide) (extra_free s.left s.right _) ?_ (by decide) (by decide) ?_
  · simp [row5,Fin.sum_univ_succ]
  · have he : ∀ i j : Fin 5, i.val+j.val ≤ 10 ∧ extra i+extra j ≤ 2 ∧
        5*(row5 i+row5 j) < 106+7*(i.val+j.val)+5 ∧
        row5 i+row5 j ≤ 24+4*(extra i+extra j) := by decide
    intro i j k hk
    obtain ⟨hp,hq,hh,hl⟩ := he i j
    exact h.vanish hp hq (by omega) (by omega)

theorem Test.relation (s : Test α β c) (h : Prices c) :
    c 2 2 24 * c 6 2 30 = c 4 2 27 ^ 2 := by
  by_contra hn
  have hl := h.last (p:=8) (by decide) (by decide) (s.cancel h)
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (s.det5 h)
  have e0 := congrFun hh 0
  have e1 := congrFun hh 1
  have e2 := congrFun hh 2
  have e3 := congrFun hh 3
  have e4 := congrFun hh 4
  have z0 : c 4 1 23 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z1 : c 3 2 25 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z2 : c 5 1 24 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z3 : c 4 2 26 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z4 : c 5 2 28 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z5 : c 6 1 25 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z6 : c 7 1 27 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,leading,extra,row5,
    Fin.ext_iff] at e0 e1 e2 e3 e4
  simp only [z0,z1,z2,z3,z4,z5,z6,zero_mul,add_zero,zero_add] at e0 e1 e2 e3 e4
  have h0 := (mul_eq_zero.mp e2).resolve_left h.two
  simp only [h0,mul_zero,zero_add] at e0 e1 e3
  have h4 := (mul_eq_zero.mp e4).resolve_left hl
  have h3 : v 3 = 0 := by
    apply (mul_eq_zero.mp (show (c 2 2 24 * c 6 2 30 - c 4 2 27 ^ 2)*v 3 = 0 by
      linear_combination c 2 2 24 * e3 - c 4 2 27 * e1)).resolve_left (sub_ne_zero.mpr hn)
  rw [h3,mul_zero,add_zero] at e1
  have h1 := (mul_eq_zero.mp e1).resolve_left h.two
  simp only [h1,h3,mul_zero,zero_add,add_zero] at e0
  have h2 := (mul_eq_zero.mp e0).resolve_left h.two
  apply hv
  funext i
  fin_cases i <;> assumption

def row6 : Fin 6 → ℕ := ![11,12,13,15,16,12]

theorem Test.det6 (s : Test α β c) (h : Prices c) :
    (leading c extra row6 row6).det = 0 := by
  refine s.singular (d:=5) (n:=158) (by decide) extra row6 row6
    (by decide) (extra_free s.left s.right _) ?_ (by decide) (by decide) ?_
  · simp [row6,Fin.sum_univ_succ]
  · have he : ∀ i j : Fin 6, i.val+j.val ≤ 10 ∧ extra i+extra j ≤ 2 ∧
        5*(row6 i+row6 j) < 106+7*(i.val+j.val)+5 ∧
        row6 i+row6 j ≤ 24+4*(extra i+extra j) := by decide
    intro i j k hk
    obtain ⟨hp,hq,hh,hl⟩ := he i j
    exact h.vanish hp hq (by omega) (by omega)

theorem Test.impossible (s : Test α β c) (h : Prices c) : False := by
  have he := s.relation h
  have hl := h.last (p:=10) (by decide) (by decide) (s.cancel h)
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (s.det6 h)
  have e0 := congrFun hh 0
  have e1 := congrFun hh 1
  have e2 := congrFun hh 2
  have e3 := congrFun hh 3
  have e4 := congrFun hh 4
  have e5 := congrFun hh 5
  have z0 : c 5 1 23 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z1 : c 3 2 25 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z2 : c 5 2 28 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z3 : c 6 1 24 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z4 : c 4 2 26 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z5 : c 6 2 29 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z6 : c 7 1 25 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  have z7 : c 8 1 27 = 0 := h.vanish (by decide) (by decide) (by decide) (by decide)
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,leading,extra,row6,
    Fin.ext_iff] at e0 e1 e2 e3 e4 e5
  simp only [z0,z1,z2,z3,z4,z5,z6,z7,zero_mul,add_zero,zero_add] at e0 e1 e2 e3 e4 e5
  have h0 := (mul_eq_zero.mp e2).resolve_left h.two
  simp only [h0,mul_zero,zero_add] at e0 e1 e3 e4
  have h4 : v 4 = 0 := by
    apply (mul_eq_zero.mp (show (c 2 2 24 * c 7 2 31)*v 4 = 0 by
      linear_combination c 2 2 24 * e3 - c 4 2 27 * e1 - v 3 * he)).resolve_left
        (mul_ne_zero h.two h.seven)
  rw [h4,mul_zero,zero_add] at e5
  have h5 := (mul_eq_zero.mp e5).resolve_left hl
  simp only [h4,h5,mul_zero,add_zero] at e4 e0
  have h3 := (mul_eq_zero.mp e4).resolve_left h.seven
  rw [h3,mul_zero,add_zero] at e1
  have h1 := (mul_eq_zero.mp e1).resolve_left h.two
  simp only [h1,h3,mul_zero,zero_add,add_zero] at e0
  have h2 := (mul_eq_zero.mp e0).resolve_left h.two
  apply hv
  funext i
  fin_cases i <;> assumption


end J2.FourHundred.FifteenThree
