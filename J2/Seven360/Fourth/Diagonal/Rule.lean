module

public import J2.Seven360.Fourth.Diagonal.Trace
public import J2.Residue.Piece

/-! # Multiplication by the diagonal variable -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {D' : Type*} [CommRing D'] {φ : K[X] → D'} {κ : K →+* D'}
    {p q r s u v : D'}

structure Rule (φ : K[X] → D') (κ : K →+* D') (A : K[X]) (d : ℕ) (p : D') : Prop where
  sum : ∀ P Q, φ (P+Q) = φ P+φ Q
  scalar : ∀ a H, φ (C a*H) = κ a*φ H
  step : ∀ H, φ (X^d*H) = p*φ (A*H)

theorem diagonal (d n : ℕ) (A B H : K[X]) (hd : 0 < d) :
    Rule (fun P => diag d n A B (H*P)) ((drop n).comp C) A d (drop n X) := by
  refine ⟨fun P Q => ?_,fun a P => ?_,fun P => ?_⟩
  · rw [mul_add,diag_add]
  · rw [mul_left_comm,diag_mul,RingHom.comp_apply]
  rw [mul_left_comm,diag_step _ _ _ hd,mul_left_comm H]

theorem Rule.power (h : Rule φ κ A d p) (H : K[X]) (i : ℕ) :
    φ (X^(d*i)*H) = p^i*φ (A^i*H) := by
  induction i generalizing H with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,pow_add,mul_comm (X^(d*i)),mul_assoc,h.step,mul_left_comm A,ih,
      ← mul_assoc,← pow_succ',pow_succ A,mul_assoc]

theorem Rule.vanish (h : Rule φ κ A d p) (hn : p^n = 0) (hd : X^(d*n) ∣ P) :
    φ P = 0 := by
  obtain ⟨W,rfl⟩ := hd
  rw [h.power,hn,zero_mul]

theorem Rule.equal (h : Rule φ κ A d p) (hn : p^n = 0) (hd : X^(d*n) ∣ P-Q) :
    φ P = φ Q := by
  calc
    _ = φ (P-Q+Q) := by rw [sub_add_cancel]
    _ = _ := by rw [h.sum,h.vanish hn hd,zero_add]

theorem inverse_polynomial (ha : A.eval 0 ≠ 0) (n : ℕ) :
    ∃ R, X^n ∣ A*R-1 := by
  have hc := (Residue.coprime_linear ha).pow_left (m := n)
  rw [map_zero,sub_zero] at hc
  obtain ⟨u,v,e⟩ := hc
  exact ⟨v,-u,by linear_combination e⟩

theorem Rule.inverse (h : Rule φ κ A d p) (hn : p^n = 0)
    (ha : X^(d*n) ∣ A*R-1) (H : K[X]) :
    φ (A*(R*H)) = φ H := by
  apply h.equal hn
  rw [← mul_assoc,← sub_one_mul]
  exact dvd_mul_of_dvd_left ha _

theorem split_one (A : K[X]) : ∃ H, A = C (A.eval 0)+X*H := by
  obtain ⟨H,he⟩ := X_dvd_iff.mpr (show (A-C (A.eval 0)).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_C,sub_self])
  exact ⟨H,by linear_combination he⟩

end Diagonal

end Fourth

end J2.Seven360
