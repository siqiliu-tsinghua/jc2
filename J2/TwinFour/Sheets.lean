module

public import J2.TwinFour.Pole

/-! # Determining two polynomial degrees from the two signs of a quadratic extension -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}
variable {α₁ α₂ β₁ β₂ γ : RatPlane K} {σ τ : Plane K →+* RatPlane K}
    {Z E D₀ S : Plane K}

/-- On a sheet the first coordinate has a simple pole, the second
has a nonconstant residue, and the extra generator has prescribed sign. -/
structure Sheet (σ : Plane K →+* RatPlane K) (Z H R : Plane K) (m : ℕ) (c : K) : Prop where
  const : σ.comp MvPolynomial.C = base K
  lead : ∃ f g : K[X], f ≠ 0 ∧ g.natDegree = 1 ∧ Pole 1 (σ Z) f ∧ Pole 0 (σ H) g ∧
    Pole m (σ R) (C c*f^m)

def form (Z H R P Q : Plane K) := subst Z H P+R*subst Z H Q

theorem comp_nonconstant (hd : g.natDegree = 1) (he : f.comp g = 0) : f = 0 :=
  (comp_eq_zero_iff.mp he).resolve_right (by
    rintro ⟨_,h⟩
    rw [h,natDegree_C] at hd
    contradiction)

theorem Sheet.project (h : Sheet σ Z H R m c) (hp : Bound (axis 0) P (↑(m+n:ℕ)))
    (hq : Bound (axis 0) Q n) (hl : Pole (m+n) (σ (form Z H R P Q)) 0) :
    coeffX P (m+n)+C c*coeffX Q n = 0 := by
  obtain ⟨f,g,hf,hg,hz,hh,hr⟩ := h.lead
  rw [form,map_add,map_mul,map_subst,map_subst,h.const] at hl
  have he := ((hz.specialize hh hp).add (hr.mul (hz.specialize hh hq))).unique hl
  apply comp_nonconstant hg
  rw [add_comp,mul_comp,C_comp]
  apply mul_left_cancel₀ (pow_ne_zero (m+n) hf)
  rw [pow_add] at he ⊢
  linear_combination he

theorem axis_total (P : Plane K) : Bound (axis 0) P (P.totalDegree:ℤ) := by
  intro d hd
  have hh := degree_mem hd
  rw [degree_pair] at hh
  rw [wt_axis]
  omega

theorem axis_drop (hp : Bound (axis 0) P ((i:ℤ)+1)) (he : coeffX P (i+1) = 0) :
    Bound (axis 0) P i := by
  apply bound_of_coeffX
  intro j hj
  by_cases h : j = i+1
  · rwa [h]
  exact hp.coeffX_zero (by omega)

structure Sheets (σ τ : Plane K →+* RatPlane K) (Z H R : Plane K) (m : ℕ) : Prop where
  pos : Sheet σ Z H R m 1
  neg : Sheet τ Z H R m (-1)

variable [CharZero K]

theorem Sheets.drop (h : Sheets σ τ Z H R m)
    (hp : Bound (axis 0) P (↑(m+n:ℕ))) (hq : Bound (axis 0) Q n)
    (hl : Pole (m+n) (σ (form Z H R P Q)) 0)
    (hr : Pole (m+n) (τ (form Z H R P Q)) 0) :
    coeffX P (m+n) = 0 ∧ coeffX Q n = 0 := by
  have ha := h.pos.project hp hq hl
  have hb := h.neg.project hp hq hr
  rw [map_one,one_mul] at ha
  rw [map_neg,map_one,neg_one_mul] at hb
  constructor
  · apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
    linear_combination ha+hb
  apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
  linear_combination ha-hb

theorem Sheets.bound (h : Sheets σ τ Z H R m)
    (hl : Limited (m+n) (σ (form Z H R P Q)))
    (hr : Limited (m+n) (τ (form Z H R P Q))) :
    Bound (axis 0) P (↑(m+n:ℕ)) ∧ Bound (axis 0) Q n := by
  suffices hh : ∀ i : ℕ, n ≤ i → Bound (axis 0) P (↑(m+i:ℕ)) → Bound (axis 0) Q i →
      Bound (axis 0) P (↑(m+n:ℕ)) ∧ Bound (axis 0) Q n by
    exact hh (n+P.totalDegree+Q.totalDegree) (by omega) ((axis_total P).mono (by omega))
      ((axis_total Q).mono (by omega))
  intro i
  induction i with
  | zero =>
    intro hi hp hq
    obtain rfl : n = 0 := by omega
    exact ⟨hp,hq⟩
  | succ i ih =>
    intro hi hp hq
    rcases hi.eq_or_lt with rfl|he
    · exact ⟨hp,hq⟩
    obtain ⟨hx,hy⟩ := h.drop hp hq (hl.grow (by omega)) (hr.grow (by omega))
    exact ih (by omega) (axis_drop (hp.mono (by omega)) hx) (axis_drop (hq.mono (by omega)) hy)

omit [CharZero K] in
theorem axis_zero (hp : Bound (axis 0) P 0) (he : coeffX P 0 = 0) : P = 0 := by
  have hh := Bound.expand_x (n := 0) hp
  simpa [he] using hh

omit [CharZero K] in
theorem Sheet.injective (h : Sheet σ Z H R m c) (he : subst Z H P = 0) : P = 0 := by
  obtain ⟨f,g,hf,hg,hz,hh,_⟩ := h.lead
  have he' := congrArg σ he
  rw [map_subst,h.const,map_zero] at he'
  suffices hv : ∀ i : ℕ, Bound (axis 0) P i → P = 0 from hv _ (axis_total P)
  intro i
  induction i with
  | zero =>
    intro hp
    have hh' := hz.specialize hh hp
    rw [he'] at hh'
    have hv := hh'.unique (Pole.zero _)
    rw [pow_zero,one_mul] at hv
    exact axis_zero hp (comp_nonconstant hg hv)
  | succ i ih =>
    intro hp
    have hh' := hz.specialize hh hp
    rw [he'] at hh'
    exact ih (axis_drop (hp.mono (by omega)) (comp_nonconstant hg
      ((mul_eq_zero.mp (hh'.unique (Pole.zero _))).resolve_left (pow_ne_zero _ hf))))

theorem Sheets.zero (h : Sheets σ τ Z H R m) (he : form Z H R P Q = 0) : P = 0 ∧ Q = 0 := by
  have hl : Pole (m+0) (σ (form Z H R P Q)) 0 := by rw [he,map_zero];exact Pole.zero _
  have hr : Pole (m+0) (τ (form Z H R P Q)) 0 := by rw [he,map_zero];exact Pole.zero _
  obtain ⟨hp,hq⟩ := h.bound hl.bound hr.bound
  have hv := axis_zero hq (h.drop hp hq hl hr).2
  rw [form,hv,map_zero,mul_zero,add_zero] at he
  exact ⟨h.pos.injective he,hv⟩

theorem Sheets.equal (h : Sheets σ τ Z H R m) (he : form Z H R P Q = form Z H R U V) :
    P = U ∧ Q = V := by
  have hf : form Z H R (P-U) (Q-V) = 0 := by
    unfold form at he ⊢
    rw [map_sub,map_sub]
    linear_combination he
  exact ⟨sub_eq_zero.mp (h.zero hf).1,sub_eq_zero.mp (h.zero hf).2⟩

end J2.TwinFour
