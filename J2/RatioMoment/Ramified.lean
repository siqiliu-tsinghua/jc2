module

public import J2.RatioMoment.Zoom

/-! # Polynomial tests on a split of arbitrary positive numerator -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Cluster

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b m n w i j N M : ℕ} {v : K}

structure Ramified (a b m n : ℕ) (P Q U V : Plane K) : Prop where
  ap : 0 < a
  bp : 0 < b
  height : 0 < m
  left : Bound (inward a b) P (-((a:ℤ)*m))
  right : Bound (inward a b) Q (-((a:ℤ)*n))
  eq : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ U = MvPolynomial.C α*focus a b m P ∧
      V = MvPolynomial.C β*focus a b n Q

namespace Ramified

private theorem form (h : Bound (inward a b) Q (-((a:ℤ)*n))) (w : ℕ) :
    zoom a b (y K^w*Q) = x K^(a*(w+n))*(y K^w*focus a b n Q) := by
  have he : zoom a b Q = x K^(a*n)*focus a b n Q := by
    rw [← Nat.cast_mul] at h
    simpa only [focus,Nat.cast_mul] using zoom_eq h
  rw [map_mul,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
    mul_pow,he,← pow_mul,Nat.mul_add,pow_add,mul_mul_mul_comm]

variable (s : Ramified a b m n P Q U V)
include s

theorem descend (h : Value P (y K^w*Q) m N i v) (hi : j+a*(w+n) = b*i+a*(m-1))
    (hn : a*m+(a*(w+n)+M) ≤ b*N) :
    ∃ c : K, c ≠ 0 ∧ AtIndex U (y K^w*V) m M j (c*v) := by
  obtain ⟨α,β,ha,hb,rfl,rfl⟩ := s.eq
  have hh := h.zoom_to s.height s.ap s.bp s.left (form s.right _) hi hn
  rw [mul_left_comm (y K^w)]
  exact ⟨β/α,div_ne_zero hb ha,hh.scale ha β⟩

theorem skipped (read : Value P (y K^w*Q) m N 0 0)
    (hc : ¬j+a*(w+n) ≡ a*(m-1) [MOD b]) (hn : a*m+(a*(w+n)+M) ≤ b*N) :
    AtIndex U (y K^w*V) m M j 0 := by
  obtain ⟨α,β,ha,_,rfl,rfl⟩ := s.eq
  obtain ⟨D,R,hw,ho,_⟩ := read
  have ht := hw.zoom s.height ho s.ap s.bp s.left (l := a*(w+n)+M) hn
  rw [form s.right] at ht
  obtain ⟨S,hS,hR⟩ := ht.unpad
  rw [mul_left_comm (y K^w)]
  apply AtIndex.scale_zero _ ha β
  refine ⟨_,_,hS,?_⟩
  rw [← entry_pad S j (m-1) (a*(w+n)),← hR]
  exact entry_zoom_zero R s.bp hc

theorem earlier (read : ∀ k < i, Value P (y K^w*Q) m N k 0)
    (hl : a*(m-1) ≤ j+a*(w+n)) (hi : j+a*(w+n) < b*i+a*(m-1))
    (hn : a*m+(a*(w+n)+M) ≤ b*N) :
    AtIndex U (y K^w*V) m M j 0 := by
  by_cases hc : j+a*(w+n) ≡ a*(m-1) [MOD b]
  · obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hl).mp hc.symm
    have hk' : k < i := Nat.lt_of_mul_lt_mul_left (by omega : b*k < b*i)
    obtain ⟨c,_,hv⟩ := s.descend (read k hk') (by omega : j+a*(w+n) = b*k+a*(m-1)) hn
    rwa [mul_zero] at hv
  have h₀ : 0 < i := by
    by_contra! hh
    rw [show i = 0 by omega,mul_zero] at hi
    omega
  exact s.skipped (read 0 h₀) hc hn

end Ramified

end J2.RatioMoment
