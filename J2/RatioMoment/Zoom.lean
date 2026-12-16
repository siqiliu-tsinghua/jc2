module

public import J2.RatioMoment.Control
public import J2.Residue.FirstIndex
public import J2.PowerTrace.Split

/-! # Transport of polynomial moments through one ramified split -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Cluster

variable {K : Type*} [Field K] {P Q U V : Plane K} {b m n w i j N M l : ℕ} {v : K}

/-- One inward step, with optional ramification in the local parameter. -/
structure Step (b m n : ℕ) (P Q U V : Plane K) : Prop where
  pos : 0 < b
  height : 0 < m
  left : Bound (inward 1 b) P (-(m:ℤ))
  right : Bound (inward 1 b) Q (-(n:ℤ))
  eq : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ U = MvPolynomial.C α*focus 1 b m P ∧
      V = MvPolynomial.C β*focus 1 b n Q

private theorem form (h : Bound (inward 1 b) Q (-(n:ℤ))) (w : ℕ) :
    zoom 1 b (y K^w*Q) = x K^(w+n)*(y K^w*focus 1 b n Q) := by
  have he : zoom 1 b Q = x K^n*focus 1 b n Q := by
    simpa only [focus,Nat.cast_one,one_mul] using
      (zoom_eq (a := 1) (b := b) (m := n) (P := Q) (by simpa using h))
  rw [map_mul,map_pow,show zoom 1 b (y K) = x K^1*y K from subst_y _ _,pow_one,
    mul_pow,he,pow_add,mul_mul_mul_comm]

namespace Step

theorem descend (s : Step b m n P Q U V)
    (h : Value P (y K^w*Q) m N i v) (hi : j+(w+n) = b*i+(m-1))
    (hn : m+(w+n+M) ≤ b*N) :
    ∃ c : K, c ≠ 0 ∧ AtIndex U (y K^w*V) m M j (c*v) := by
  obtain ⟨α,β,ha,hb,rfl,rfl⟩ := s.eq
  have hh := h.zoom_to s.height (by decide : 0 < 1) s.pos (by simpa using s.left)
    (form s.right _) (j := j) (M := M) (by simpa) (by simpa)
  rw [mul_left_comm (y K^w)]
  exact ⟨β/α,div_ne_zero hb ha,hh.scale ha β⟩

/-- Inside the range of zero parent rows all child tests vanish. A child
index outside the image of the lattice vanishes by ramification alone. -/
theorem earlier (s : Step b m n P Q U V) (hp : (border P).Monic)
    (he : (border P).rootMultiplicity 0 = m)
    (h : ∀ k < i, Quiet P Q N k) (hl : m-1 ≤ j+(w+n))
    (hi : j+(w+n) < b*i+(m-1)) (hn : m+(w+n+M) ≤ b*N) :
    AtIndex U (y K^w*V) m M j 0 := by
  have read (k : ℕ) (hk : k < i) : Value P (y K^w*Q) m N k 0 := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (h k hk).at_order hp he s.height w
  by_cases hc : j+(w+n) ≡ 1*(m-1) [MOD b]
  · rw [one_mul] at hc
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hl).mp hc.symm
    have hk' : k < i := Nat.lt_of_mul_lt_mul_left (by omega : b*k < b*i)
    obtain ⟨c,_,hv⟩ := s.descend (read k hk') (by omega : j+(w+n) = b*k+(m-1)) hn
    rwa [mul_zero] at hv
  have h₀ : 0 < i := by
    by_contra! hh
    rw [show i = 0 by omega,mul_zero] at hi
    omega
  obtain ⟨α,β,ha,_,rfl,rfl⟩ := s.eq
  obtain ⟨D,R,hw,ho,_⟩ := read 0 h₀
  have ht := hw.zoom s.height ho (by decide : 0 < 1) s.pos (by simpa using s.left)
    (l := w+n+M) (by simpa)
  rw [form s.right] at ht
  obtain ⟨S,hS,hR⟩ := ht.unpad
  rw [mul_left_comm (y K^w)]
  apply AtIndex.scale_zero _ ha β
  refine ⟨_,_,hS,?_⟩
  rw [← entry_pad S j (m-1) (w+n),← hR]
  exact entry_zoom_zero R s.pos hc

end Step

end J2.RatioMoment
