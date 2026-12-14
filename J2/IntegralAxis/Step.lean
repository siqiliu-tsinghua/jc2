module

public import J2.IntegralAxis.Specialize
public import J2.IntegralAxis.Gap

/-! # The first nonzero root coefficient above the polynomial part -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem rhs_coeff (k : ℕ) (a b c : K) (φ : Polynomial K) (n : ℕ) :
    (RHS k a b c φ).coeff (n+1+1) =
      -((n:K)+2)*a*φ.coeff (n+1+1)-((n:K)+1)*b*φ.coeff (n+1)+
        ((k:K)-n)*c*φ.coeff n := by
  rw [RHS,coeff_add,coeff_C_mul,coeff_X_mul,spin_coeff,spin_coeff]
  push_cast
  ring

theorem Reduced.step (h : Reduced k s u a b c f g φ) (hn : n < 2*k) :
    (cubeFlow k s u φ).coeff (n+1)+((n:K)+2)*a*φ.coeff (n+1+1)+
      ((n:K)+1)*b*φ.coeff (n+1)-((k:K)-n)*c*φ.coeff n = 0 := by
  have he := h.action.coeff (by omega : n+1+1 < 2*k+2)
  rw [coeff_X_mul,rhs_coeff] at he
  linear_combination he

def Silent (k i : ℕ) (φ : Polynomial K) : Prop := ∀ n, k < n → n < i → φ.coeff n = 0

theorem Silent.before (h : Silent k i φ) (hn : k ≤ n) (hi : n < i) (a : K) :
    ((k:K)-n)*a*φ.coeff n = 0 := by
  rcases hn.eq_or_lt with rfl|hl
  · rw [sub_self,zero_mul,zero_mul]
  rw [h _ hl hi,mul_zero]

theorem Silent.spin_at (h : Silent k i φ) (hn : k < n) (hi : n ≤ i)
    (m : ℕ) (s u : K) :
    (spin k m s u φ).coeff n = ((m:K)-n)*s*φ.coeff n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [spin_coeff,h.before (by omega : k ≤ n) (by omega) u,add_zero,Nat.cast_succ]

theorem Silent.spin (h : Silent k i φ) (m : ℕ) (s u : K) :
    Silent k i (spin k m s u φ) := by
  intro n hn hi
  rw [h.spin_at hn hi.le,h n hn hi,mul_zero]

theorem Silent.equation (h : Silent k i φ) (hr : Reduced k s u a b c f g φ)
    (hn : k < n) (hi : n ≤ i) (ht : i < 2*k) :
    (n:K)*(b-((k:K)-n)*(2*k-n)*s^3)*φ.coeff n + ((n:K)+1)*a*φ.coeff (n+1) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have he := hr.step (by omega : n < 2*k)
    rw [cubeFlow,((h.spin 0 s u).spin k s u).spin_at hn hi,
      (h.spin 0 s u).spin_at hn hi,h.spin_at hn hi,h.before (by omega : k ≤ n) (by omega) c] at he
    push_cast at he ⊢
    linear_combination he

variable [CharP K p]

theorem Reduced.index (h : Reduced k s u a b c f g φ) (hk : 2 ≤ k) (hp : 12*k < p) :
    ∃ i, k < i ∧ i < 2*k ∧ φ.coeff i ≠ 0 ∧ Silent k i φ := by
  classical
  have h₁ : (18:K) ≠ 0 := by
    exact_mod_cast Good.natCast_nonzero (K := K) (p := p) (by decide : 0 < 18) (by omega)
  have hs := h.toRoot.tail hk h₁
  obtain ⟨h₂,h₃,h₄⟩ := Nat.find_spec hs
  refine ⟨Nat.find hs,h₂,h₃,h₄,?_⟩
  intro n hn hi
  by_contra hz
  exact (Nat.find_min hs hi) ⟨hn,hi.trans h₃,hz⟩

theorem Reduced.next (h : Reduced k s u a b c f g φ) (hk : 2 ≤ k) (hp : 12*k < p)
    (ha : a ≠ 0) : φ.coeff (k+1) ≠ 0 := by
  obtain ⟨i,hk',hi,he,hs⟩ := h.index hk hp
  rcases i with _|n
  · omega
  by_cases hl : n = k
  · rw [← hl]; exact he
  have hv := hs.equation h (by omega : k < n) (by omega) hi
  rw [hs n (by omega) (by omega),mul_zero,zero_add,← Nat.cast_succ] at hv
  exact (mul_ne_zero (mul_ne_zero (Good.natCast_nonzero (K := K) (p := p)
    (by omega : 0 < n+1) (by omega)) ha) he hv).elim

theorem Reduced.resonance (h : Reduced k s u 0 b c f g φ) (hk : 2 ≤ k) (hp : 12*k < p) :
    ∃ i, k < i ∧ i < 2*k ∧ φ.coeff i ≠ 0 ∧ b = ((k:K)-i)*(2*k-i)*s^3 := by
  obtain ⟨i,hk',hi,he,hs⟩ := h.index hk hp
  have hv := hs.equation h hk' le_rfl hi
  rw [mul_zero,zero_mul,add_zero] at hv
  exact ⟨i,hk',hi,he,sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right he)).resolve_left
    (Good.natCast_nonzero (K := K) (p := p) (by omega) (by omega)))⟩

theorem Reduced.resonance_ne (h : Reduced k s u 0 b c f g φ) (hk : 3 ≤ k) (hp : 12*k < p) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨_,_,_,_,rfl⟩ := h.resonance (by omega) hp
  have hn : (k:K) ≠ 0 := Good.natCast_nonzero (p := p) (by omega) (by omega)
  have h₁ : (k:K)-1 ≠ 0 := by
    have hh := Good.natCast_nonzero (K := K) (p := p) (by omega : 0 < k-1) (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hh
  have h₂ : (k:K)-2 ≠ 0 := by
    have hh := Good.natCast_nonzero (K := K) (p := p) (by omega : 0 < k-2) (by omega)
    rwa [Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat] at hh
  simp only [zero_pow (by decide : 3 ≠ 0),mul_zero] at h
  have hl := h.step (by omega : 0 < 2*k)
  simp [cubeFlow,spin_coeff,h.base] at hl
  have hc : c = 0 := by
    apply mul_left_cancel₀ hn
    simpa using hl
  have ht := h.step (by omega : 2 < 2*k)
  norm_num [cubeFlow,spin_coeff,h.base,hc] at ht
  have hu : u ≠ 0 := by simpa [hc] using h.nonzero
  simp [h₂,hu,h₁,hn] at ht

end J2.IntegralAxis
