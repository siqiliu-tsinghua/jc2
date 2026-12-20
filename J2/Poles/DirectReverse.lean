module

public import J2.Poles.Direct
import J2.Residue.RationalWeight
import J2.Residue.DoubleMoment
public import J2.MomentOrder.Ceiling

/-! # Moment bounds at the opposite end for quotients of powers -/

@[expose] public section
noncomputable section
namespace J2.Poles.Direct
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q R U V G : Plane K} {f g A B W : K[X]} {z v J u y₀ : K}
    {r s D c k γ H a b d m n N i j t l : ℕ}

structure Window (r s D c H γ m n N i l t : ℕ) : Prop where
  hp : 0 < H
  gp : 0 < γ
  mp : 0 < m
  scale : D ≤ H*γ
  ceiling : ((γ:ℤ)-c)*↑(m*(r*H):ℕ) ≤ ↑(m*(r*(H*γ-D)):ℕ)
  silent : c*(m*(r*l)) ≤ m*(r*D)
  low : (↑(m*(r*D):ℕ)+i-↑(n*(s*D):ℕ):ℤ)*↑(m*(r*l):ℕ) < ↑(m*(r*D):ℕ)
  size : i+2*(m*(r*D)) < N
  high : n*(s*D)*(m*(r*H))+t*(m*(r*D)) < i*(m*(r*H))+m*(r*D)*(m*(r*H))

namespace Window

variable (w : Window r s D c H γ m n N i l t) (h : Data r s D c H γ P Q R f J)

include w h

theorem quiet [CharZero K] [IsAlgClosed K] {o : ℕ} (ho : 0 < o) (ho' : o ≤ l)
    (hj : j ≤ i) (hv : Read P Q G z m n r o N j v) : v = 0 := by
  have hp : PowerSource P (G*Q^n) (r*D) (n*(s*D)) c :=
    ⟨Q,s*D,n,dvd_mul_left _ _,Nat.mul_comm _ _,h.source⟩
  have hm := Nat.mul_pos w.mp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) ho)
  have hl := Nat.mul_le_mul_left m (Nat.mul_le_mul_left r ho')
  obtain ⟨_,_,hh,hq,hr⟩ := hv
  by_contra hn
  have he := hh.rational_weight hm hq (by have := w.size; omega)
    (hr.trans_ne hn) ((hp.denominator w.mp).centered z) (by exact_mod_cast (Nat.mul_le_mul_left c hl).trans w.silent)
  have ht : (0:ℤ) < ↑(m*(r*D):ℕ) := by
    exact_mod_cast Nat.mul_pos w.mp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) h.dp)
  have hx : (0:ℤ) ≤ ↑(m*(r*D):ℕ)+j-↑(n*(s*D):ℕ) :=
    nonneg_of_mul_nonneg_left (ht.le.trans he) (by exact_mod_cast hm)
  apply w.low.not_ge
  exact he.trans (mul_le_mul (by omega) (by exact_mod_cast hl) (by omega) (by omega))

theorem reverse :
    Moment.Ratio (invert γ (m*(r*H)) (P^m)) (invert γ (n*(s*H)) (Q^n))
      (m*(r*(H*γ-D))) (n*(s*(H*γ-D))) ((γ:ℤ)-c) := by
  have hd (u : ℕ) : u*D+u*(H*γ-D) = u*H*γ := by
    rw [← mul_add,Nat.add_sub_of_le w.scale,mul_assoc]
  have ht := h.table.source h.source
    (by have := h.bound; rw [add_mul] at this; omega) (hd r) (hd s)
  have ho : Moment.Order (invert γ (r*H) P) (invert γ (s*H) Q)
      (r*(H*γ-D)) (s*(H*γ-D)) ((γ:ℤ)-c) := by
    obtain ⟨u,hu⟩ := ht
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  have hp : invert γ (m*(r*H)) (P^m) = (invert γ (r*H) P)^m := by
    unfold invert
    rw [Nat.cast_mul m,mul_assoc,h.table.first.reindex_pow]
  rw [hp,Nat.mul_comm n (s*H),h.table.invert_power,Nat.mul_comm n]
  exact (ho.power n).denominator w.mp

theorem test [CharZero K] [IsAlgClosed K] {p : ℕ} (hp : p < t)
    (he : ∀ j < i, ∀ (G : Plane K) (u : K), AtIndex (P^m) (G*Q^n) (m*(r*H)) N j u → u = 0) :
    AtIndex (P^m) (vertical (X^p)*Q^n) (m*(r*H)) N i 0 := by
  have hm := Nat.mul_pos w.mp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) w.hp)
  obtain ⟨S,hS⟩ := table (h.table.monic.pow m) hm w.gp
    (n:=n*(s*H)) (by rw [Nat.cast_mul m,mul_assoc]; exact h.table.first.pow _)
    (by rw [Nat.cast_mul n,mul_assoc]; exact h.table.second.pow _)
  have hd (u v : ℕ) : v*(u*D)+v*(u*(H*γ-D)) = v*(u*H)*γ := by
    rw [← mul_add,← mul_add,Nat.add_sub_of_le w.scale]; ring
  refine MomentOrder.reverse_test hS hm w.gp (w.reverse h) (hd r m) (hd s n)
    w.ceiling (natDegree_X_pow _) (monic_X.pow _) ?_ ?_
  · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) w.high
  intro a ha j hj
  refine ⟨X^a,monic_X.pow _,natDegree_X_pow _,fun u hu => he j ?_ _ u hu⟩
  apply (Nat.mul_lt_mul_right hm).mp
  have h₀ := Nat.mul_le_mul_right (m*(r*D)) (show a+1 ≤ t by omega)
  have := w.high
  omega

end Window

end J2.Poles.Direct
