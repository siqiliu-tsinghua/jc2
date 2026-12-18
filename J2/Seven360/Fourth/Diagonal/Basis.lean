module

public import J2.Seven360.Fourth.Diagonal.Rule

/-! # A two-dimensional recurrence for quadratic diagonals -/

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

theorem Rule.stride (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) (H : K[X]) : φ (X*(X*R*H)) = p*φ H := by
  rw [← mul_assoc,← mul_assoc,← sq,mul_assoc,h.step,h.inverse hn ha]

theorem Rule.expand (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) (Q : K[X]) :
    ∃ (u v : D') (Y : K[X]), ∀ H, φ (Q*H) =
      u*φ (X*R*H)+v*φ H+p*φ (Y*H) := by
  obtain ⟨P,e⟩ := split_one A
  obtain ⟨B,t⟩ := split_one Q
  obtain ⟨D,g⟩ := split_one B
  refine ⟨κ (B.eval 0)*κ (A.eval 0),κ (Q.eval 0),C (B.eval 0)*P+A*D,fun H => ?_⟩
  have hh : φ (X*H) = κ (A.eval 0)*φ (X*R*H)+p*φ (P*H) := by
    calc
      _ = φ (A*(R*(X*H))) := (h.inverse hn ha _).symm
      _ = φ (C (A.eval 0)*(X*R*H)+X*(X*R*(P*H))) := by
        conv_lhs => rw [e]
        ring_nf
      _ = _ := by rw [h.sum,h.scalar,h.stride hn ha]
  have ht : Q*H = C (Q.eval 0)*H+C (B.eval 0)*(X*H)+X^2*(D*H) := by
    conv_lhs => rw [t,g]
    ring
  rw [ht,h.sum,h.sum,h.scalar,h.scalar,h.step,hh,add_mul,h.sum,mul_assoc (C _),h.scalar,
    mul_assoc A]
  ring

theorem Rule.basis (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) (Q : K[X]) :
    ∃ u v, ∀ H, φ (Q*H) = u*φ (X*R*H)+v*φ H := by
  suffices ∀ k : ℕ, ∃ (u v : D') (Y : K[X]), ∀ H,
      φ (Q*H) = u*φ (X*R*H)+v*φ H+p^k*φ (Y*H) by
    obtain ⟨u,v,Y,e⟩ := this n
    exact ⟨u,v,fun H => by rw [e,hn,zero_mul,add_zero]⟩
  intro k
  induction k with
  | zero => exact ⟨0,0,Q,fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨a,b,Y,e⟩ := ih
    obtain ⟨r,s,Z,g⟩ := h.expand hn ha Y
    exact ⟨a+p^k*r,b+p^k*s,Z,fun H => by rw [e,g,pow_succ];ring⟩

theorem Rule.square (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) (H : K[X]) :
    φ (X*R*(X*R*H)) = p*φ (R*H) := by
  rw [show X*R*(X*R*H) = X*(X*R*(R*H)) by ring,h.stride hn ha]

end Diagonal

end Fourth

end J2.Seven360
