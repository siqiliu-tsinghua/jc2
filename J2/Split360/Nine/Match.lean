module

public import J2.Split360.Nine.PairRows

/-! # Matching the ramified slopes and the odd linear factors -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem Sides.slopes (h : Sides G U V b u v a c) : c^2= -a^2 := by
  have h₁ : pair b^7 ∣ term 3 36 G 14 := h.cube (by decide) (by decide)
  have h₂ : pair b^8 ∣ term 3 36 G 16 := h.cube (by decide) (by decide)
  obtain ⟨p,hp⟩ := pair_constant (term_degree h.degree 3 14) h₁
  obtain ⟨q,hq⟩ := pair_constant (term_degree h.degree 3 16) h₂
  have hu : atRoot G b 3 14 7= -atRoot G 0 3 14 7 := by
    rw [atRoot,atRoot,pair_lead hp (.inr rfl),pair_lead hp (.inl rfl),eval_C,eval_C]
    ring
  have hv : atRoot G b 3 16 8=atRoot G 0 3 16 8 := by
    rw [atRoot,atRoot,pair_lead hq (.inr rfl),pair_lead hq (.inl rfl),eval_C,eval_C]
    ring
  rw [h.right.ratio,h.left.ratio,hu,mul_neg] at hv
  apply mul_right_cancel₀ h.left.polar
  linear_combination -hv

theorem Sides.lead (h : Sides G U V b u v a c) (hk : k ≤ 5)
    (hf : term 6 36 G (2*k+1)=pair b^k*f) :
    (-b)^k*f.eval 0=u*(rowAt 6 U 0).coeff (2*k) := by
  have he := h.left.odd k hk
  rw [atRoot,pair_lead hf (.inl rfl),mul_zero,zero_sub] at he
  exact he

theorem Sides.linear (h : Sides G U V b u v a c) (hk : k ≤ 5) :
    ∃ f : K[X], term 6 36 G (2*k+1)=pair b^k*f ∧ f.natDegree ≤ 1 := by
  have hd : pair b^k ∣ term 6 36 G (2*k+1) := by
    simpa only [show (2*k+1)/2=k by omega] using h.sixth (i:=2*k+1) (by omega)
  obtain ⟨f,hf,he⟩ := pair_short (term_degree h.degree 6 (2*k+1)) hd
  exact ⟨f,hf,by omega⟩

variable [CharZero K]

theorem Sides.matching (h : Sides G U V b u v a c) (hk : k ≤ 5)
    (hf : term 6 36 G (2*k+1)=pair b^k*f) :
    u*f.eval b=v*f.eval 0 := by
  have he := h.right.odd k hk
  have hd : (c/a)^2 = -1 := by
    rw [div_pow,h.slopes,neg_div,div_self (pow_ne_zero _ h.left.angle.nz)]
  rw [atRoot,pair_lead hf (.inr rfl),show 2*b-b=b by ring,
    h.left.angle.compare h.right.angle (by omega : 2*k<18),hd] at he
  have ht := h.lead hk hf
  rw [show -b= -1*b by ring,mul_pow] at ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
    (pow_ne_zero k h.nz))
  have hx : (-1:K)^k*(-1)^k=1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  linear_combination (-1:K)^k*u*he - v*ht + u*v*(rowAt 6 U 0).coeff (2*k)*hx

theorem Sides.antisymmetric (h : Sides G U V b u v a c)
    (hf : term 6 36 G 7=pair b^3*f) (he : f.eval 0+f.eval b=0) :
    u+v=0 := by
  have hp := h.lead (k:=3) (by decide) hf
  have hn : f.eval 0 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hp
    exact mul_ne_zero h.left.nz h.left.angle.six hp.symm
  apply mul_right_cancel₀ hn
  linear_combination u*he - h.matching (k:=3) (by decide) hf

end J2.Split360.Nine
