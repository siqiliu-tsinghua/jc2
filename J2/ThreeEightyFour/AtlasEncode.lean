module

public import J2.ThreeEightyFour.AtlasReadings
public import J2.ThreeEightyFour.Atlas.Twenty.Coordinates

/-! # Encoding the angular equations over the residue field -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t k u y b r i s : K}

def ew₀ (x : Form) : Form := 1+8*(x*x)
def ec₀ (x : Form) : Form := 20+24*x+64*(x*x*x)
def er₀ (x u : Form) : Form := x-u*ew₀ x
def et₀ (x u : Form) : Form := ew₀ x-u*ec₀ x
def ed₀ (x u : Form) : Form := 1+8*(u*u)*ew₀ x-16*u*x

def inputForm (a s : Form) (j : ℕ) : Form :=
  readings .snd .third a s ((1-.fst)*.third)
    (er₀ .fst .snd) (ec₀ .fst) (et₀ .fst .snd) (ed₀ .fst .snd) j

def env (k u y b : K) : Env K := ⟨k,u,y,b⟩

theorem inputForm_eval (a s : Form) {j : ℕ} (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    (k u y b : K) :
    Form.eval (env k u y b) (inputForm a s j) =
      samples k u y (Form.eval (env k u y b) a) (Form.eval (env k u y b) s) j := by
  rcases hj with rfl|rfl|rfl|rfl <;>
    simp only [inputForm,samples,readings,ew₀,ec₀,er₀,et₀,ed₀,w₀,c₀,r₀,rem₀,offset,
      Form.eval_add,Form.eval_sub,Form.eval_mul,
      Form.eval_ofNat _ 1,Form.eval_ofNat _ 2,Form.eval_ofNat _ 8,
      Form.eval_ofNat _ 16,Form.eval_ofNat _ 20,Form.eval_ofNat _ 24,Form.eval_ofNat _ 64,
      Form.eval_ofNat _ 128,Form.eval_ofNat _ 216,Form.eval_ofNat _ 432,
      Nat.cast_one,Nat.cast_ofNat,
      Form.eval_fst,Form.eval_snd,Form.eval_third,env,pow_succ,pow_zero,one_mul]

namespace Twenty

def linear : Form := et₀ .fst .snd + 31*.third

def entry (j : ℕ) := db0[j]?.getD 0

theorem input1 : Form.test (12,6,7) 43 1512
    (inputForm .fourth linear 1 - .third*entry 0) = true := by decide +kernel

theorem input2 : Form.test (12,6,7) 43 1512
    (inputForm .fourth linear 2 - entry 1) = true := by decide +kernel

theorem input3 : Form.test (12,6,7) 43 1512
    (inputForm .fourth linear 3 - entry 2) = true := by decide +kernel

theorem input4 : Form.test (12,6,7) 43 1512
    (inputForm .fourth linear 4 - entry 3) = true := by decide +kernel

variable [CharP K 43]

theorem linear_eq (m : Mark 7 k u y b r) : Form.eval (env k u y b) linear = r := by
  have h43 : (43:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 43
  have h4 : (4:K) ≠ 0 := by
    simpa using Good.natCast_nonzero (K := K) (by decide : 0 < 4) (by decide : 4 < 43)
  apply mul_left_cancel₀ h4
  have ht : Form.eval (env k u y b) (et₀ .fst .snd) = offset k u := by
    simp only [et₀,ew₀,ec₀,offset,w₀,c₀,Form.eval_add,Form.eval_sub,Form.eval_mul,
      Form.eval_fst,Form.eval_snd,
      Form.eval_ofNat _ 1,Form.eval_ofNat _ 8,Form.eval_ofNat _ 20,Form.eval_ofNat _ 24,Form.eval_ofNat _ 64,
      Nat.cast_one,Nat.cast_ofNat,env,pow_succ,pow_zero,one_mul]
  rw [linear,Form.eval_add,ht,Form.eval_mul,Form.eval_ofNat,Form.eval_third]
  change 4*(offset k u+31*y) = _
  linear_combination -(m.seven rfl).2+y*h43

theorem inputs (m : Mark 7 k u y b r) (h : Marked A D L f U V Z w k u y b r) :
    Zeroes (env k u y b) db0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.samples_zero m.nz
  have v1 := Form.verified (env k u y b) (by decide) (by decide) input1
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),linear_eq m,Form.eval_fourth] at v1
  change samples k u y b r 1-_ = 0 at v1
  rw [h₁,zero_sub,neg_eq_zero,Form.eval_mul,Form.eval_third] at v1
  have v2 := Form.verified (env k u y b) (by decide) (by decide) input2
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),linear_eq m,Form.eval_fourth] at v2
  change samples k u y b r 2-_ = 0 at v2
  rw [h₂,zero_sub,neg_eq_zero] at v2
  have v3 := Form.verified (env k u y b) (by decide) (by decide) input3
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),linear_eq m,Form.eval_fourth] at v3
  change samples k u y b r 3-_ = 0 at v3
  rw [h₃,zero_sub,neg_eq_zero] at v3
  have v4 := Form.verified (env k u y b) (by decide) (by decide) input4
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),linear_eq m,Form.eval_fourth] at v4
  change samples k u y b r 4-_ = 0 at v4
  rw [h₄,zero_sub,neg_eq_zero] at v4
  exact ⟨(mul_eq_zero.mp v1).resolve_left m.nz,v2,v3,v4,trivial⟩

theorem representation (m : Mark 7 k u y b r) (h : Marked A D L f U V Z w k u y b r) :
    let E := env k u y b
    Form.eval E equation = 0 ∧ Form.eval E second = u ∧ Form.eval E ratio = y ∧
      Form.eval E slope = b := by
  have ht := coordinates m.nz (m.seven rfl).1 (inputs m h)
  exact ⟨equation_eval ht,second_eval ht,ratio_eval ht,slope_eval ht⟩

end Twenty

end J2.ThreeEightyFour.Atlas
