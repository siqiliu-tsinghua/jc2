module

public import J2.Check.PackedReplace

/-! # Arithmetic modulo a twenty-sixth power at the split prime -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


def segment (f : Polynomial ℕ) := f.eval base

theorem parts (f : Polynomial ℕ) (hf : f.eval 1 < base) (n : ℕ) :
    ∃ a b : Polynomial ℕ, f = a+X^n*b ∧ a.eval 1 < base ∧ b.eval 1 < base ∧
      segment a = segment f % base^n ∧ segment b = segment f / base^n := by
  induction n generalizing f with
  | zero => exact ⟨0,f,by simp,by rw [Polynomial.eval_zero]; decide, hf,by simp [segment,Nat.mod_one],by simp [segment]⟩
  | succ n ih =>
    obtain ⟨i,g,rfl⟩ := Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hf
    obtain ⟨a,b,ha,h₁,h₂,h₃,h₄⟩ := ih g (by omega)
    have h₅ : g.eval 1 = a.eval 1+b.eval 1 := by
      conv_lhs => rw [ha]
      simp
    have hu : segment (C i+X*a) < base^(n+1) := by
      simp only [segment,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,pow_succ']
      change i+base*segment a < _
      rw [h₃]
      have := Nat.mod_lt (segment g) (pow_pos (by decide : 0 < base) n)
      exact lt_of_lt_of_le (show i+base*(segment g%base^n) < base*(segment g%base^n+1) by
        rw [Nat.mul_add,Nat.mul_one,Nat.add_comm i];omega)
        (Nat.mul_le_mul_left _ this)
    have he : C i+X*g = (C i+X*a)+X^(n+1)*b := by rw [ha,pow_succ'];ring
    have hz : segment (C i+X*g) = segment (C i+X*a)+base^(n+1)*segment b := by
      conv_lhs => rw [he]
      simp [segment]
    refine ⟨_,_,he,by simp; omega,h₂,?_,?_⟩
    · rw [hz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
    rw [hz,Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < base) _),
      Nat.div_eq_of_lt hu,zero_add]

def triple (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c => a == 0 && b == 0 && c == 0
  | n+1, a, b, c =>
    (a%base+w*(b%base)+w*w*(c%base))%5189 == 0 &&
      triple w n (a/base) (b/base) (c/base)

def reduced (w : ℕ) (a : Word) : Bool :=
  a.2 < base && triple w 26 (a.1%(base^26)) (a.1/(base^26)%(base^26)) (a.1/(base^26)/(base^26))

variable [CharP K 5189]

def field (t : K) (f : Polynomial ℕ) := f.eval₂ (Nat.castRingHom K) t

theorem triple_ok (t : K) (a b c : Polynomial ℕ)
    (ha : a.eval 1 < base) (hb : b.eval 1 < base) (hc : c.eval 1 < base)
    (hh : triple w n (segment a) (segment b) (segment c) = true) :
    field t a+w*field t b+w*w*field t c = 0 := by
  induction n generalizing a b c with
  | zero =>
    simp only [triple,Bool.and_eq_true,beq_iff_eq] at hh
    rw [base_zero _ hh.1.1,base_zero _ hh.1.2,base_zero _ hh.2]
    simp [field]
  | succ n ih =>
    obtain ⟨i,a,rfl⟩ := Packed.split a
    obtain ⟨j,b,rfl⟩ := Packed.split b
    obtain ⟨k,c,rfl⟩ := Packed.split c
    simp only [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at ha hb hc
    simp only [segment,triple,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i < base),
      Nat.mod_eq_of_lt (by omega : j < base),Nat.mod_eq_of_lt (by omega : k < base),
      Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt (by omega : i < base),
      Nat.div_eq_of_lt (by omega : j < base),Nat.div_eq_of_lt (by omega : k < base),
      zero_add,Bool.and_eq_true,beq_iff_eq] at hh
    have hx : (↑(i+w*j+w*w*k:ℕ) : K) = 0 :=
      (CharP.cast_eq_zero_iff K 5189 _).mpr (Nat.dvd_of_mod_eq_zero hh.1)
    have hg := ih a b c (by omega) (by omega) (by omega) hh.2
    push_cast at hx
    simp only [field,eval₂_add,eval₂_mul,eval₂_C,eval₂_X] at hg ⊢
    linear_combination hx + t*hg

theorem reduced_ok {a : Word} (ht : t^26 = w) (he : Encodes t a u)
    (hr : reduced w a = true) : u = 0 := by
  obtain ⟨f,hf,hh,rfl⟩ := he
  rw [reduced,Bool.and_eq_true,decide_eq_true_eq,← hh,← hf] at hr
  obtain ⟨a,g,hg,ha,hh,h₁,h₂⟩ := parts f hr.1 26
  obtain ⟨b,c,hc,hb,hd,h₃,h₄⟩ := parts g hh 26
  have hv := triple_ok (n := 26) (w := w) t a b c ha hb hd (by rw [h₁,h₃,h₄,h₂]; exact hr.2)
  rw [hg,hc]
  simp only [field,eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,ht] at hv ⊢
  linear_combination hv

def correct (w : ℕ) (e : Packed.Expr) := e.all (fun m => reduced w m.2)

theorem correct_ok {σ : ℕ → K} {e : Packed.Expr}
    (ht : value σ 2 ^ 26 = w) (h : Means σ 2 e u) (hc : correct w e = true) : u = 0 := by
  induction e generalizing u with
  | nil => exact h
  | cons t e ih =>
    obtain ⟨m,a⟩ := t
    obtain ⟨r,s,hr,hs,rfl⟩ := h
    rw [correct,List.all_cons,Bool.and_eq_true] at hc
    rw [reduced_ok ht hr hc.1,ih hs hc.2,mul_zero,zero_add]

end Clock

end Fourth

end J2.Seven360
