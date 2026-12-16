module

public import J2.Parabolic.Pole

/-! # Finite pole bounds and their leading coefficients in the local rational function field -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}
variable {α₁ α₂ β₁ β₂ γ : RatPlane K} {σ τ : Plane K →+* RatPlane K}
    {Z E D₀ S : Plane K}

/-- A finite pole bound together with its coefficient at the indicated order.
The coefficient is allowed to vanish. -/
def Pole (n : ℕ) (q : RatPlane K) (f : K[X]) : Prop :=
  ∃ P, embed K (x K)^n*q = embed K P ∧ border P = f

def Limited (n : ℕ) (q : RatPlane K) := ∃ f, Pole n q f

namespace Pole

theorem unique (h : Pole n α₁ f) (k : Pole n α₁ g) : f = g := by
  obtain ⟨P,he,rfl⟩ := h
  obtain ⟨Q,ht,rfl⟩ := k
  rw [inj K (he.symm.trans ht)]

theorem regular (P : Plane K) : Pole 0 (embed K P) (border P) :=
  ⟨P,by rw [pow_zero,one_mul],rfl⟩

theorem zero (n : ℕ) : Pole n (0:RatPlane K) 0 :=
  ⟨0,by rw [map_zero,mul_zero],map_zero _⟩

theorem bound (h : Pole n α₁ f) : Limited n α₁ := ⟨_,h⟩

theorem grow (h : Pole n α₁ f) (hi : n < i) : Pole i α₁ 0 := by
  obtain ⟨P,he,_⟩ := h
  refine ⟨x K^(i-n)*P,?_,?_⟩
  · rw [map_mul,map_pow,← he,← mul_assoc,← pow_add,Nat.sub_add_cancel hi.le]
  rw [map_mul,map_pow,border_x,zero_pow (by omega : i-n ≠ 0),zero_mul]

theorem add (h : Pole n α₁ f) (k : Pole n α₂ g) : Pole n (α₁+α₂) (f+g) := by
  obtain ⟨P,he,rfl⟩ := h
  obtain ⟨Q,ht,rfl⟩ := k
  exact ⟨P+Q,by rw [map_add,mul_add,he,ht],map_add _ _ _⟩

theorem sub (h : Pole n α₁ f) (k : Pole n α₂ g) : Pole n (α₁-α₂) (f-g) := by
  obtain ⟨P,he,rfl⟩ := h
  obtain ⟨Q,ht,rfl⟩ := k
  exact ⟨P-Q,by rw [map_sub,mul_sub,he,ht],map_sub _ _ _⟩

theorem mul (h : Pole n α₁ f) (k : Pole m α₂ g) : Pole (n+m) (α₁*α₂) (f*g) := by
  obtain ⟨P,he,rfl⟩ := h
  obtain ⟨Q,ht,rfl⟩ := k
  exact ⟨P*Q,by rw [map_mul,pow_add,mul_mul_mul_comm,he,ht],map_mul _ _ _⟩

theorem pow (h : Pole n α₁ f) (m : ℕ) : Pole (n*m) (α₁^m) (f^m) := by
  obtain ⟨P,he,rfl⟩ := h
  exact ⟨P^m,by rw [map_pow,pow_mul,← mul_pow,he],map_pow _ _ _⟩

theorem specialize (h : Pole 1 α₁ f) (k : Pole 0 α₂ g) (hp : Bound (axis 0) P n) :
    Pole n (atPair (base K) α₁ α₂ P) (f^n*(coeffX P n).comp g) := by
  obtain ⟨U,he,rfl⟩ := h
  obtain ⟨V,ht,rfl⟩ := k
  rw [pow_one] at he
  rw [pow_zero,one_mul] at ht
  have hu : α₁ = embed K U/embed K (x K) := (eq_div_iff (sx_ne K)).mpr
    ((mul_comm _ _).trans he)
  rw [hu,ht]
  exact ⟨_,(clearX_at P U V hp).symm,Parabolic.clear_border _ _ _ _⟩

end Pole

theorem Limited.grow (h : Limited n α₁) (hi : n < i) : Pole i α₁ 0 := by
  obtain ⟨_,h⟩ := h
  exact h.grow hi

theorem Limited.mono (h : Limited n α₁) (hi : n ≤ i) : Limited i α₁ := by
  rcases hi.eq_or_lt with rfl|hh
  · exact h
  exact (h.grow hh).bound

theorem Limited.add (h : Limited n α₁) (k : Limited n α₂) : Limited n (α₁+α₂) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.add k).bound

theorem Limited.sub (h : Limited n α₁) (k : Limited n α₂) : Limited n (α₁-α₂) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.sub k).bound

theorem Limited.mul (h : Limited n α₁) (k : Limited m α₂) : Limited (n+m) (α₁*α₂) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.mul k).bound

end J2.TwinFour
