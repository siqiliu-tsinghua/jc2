module

public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Poles.Forced
public import J2.Poles.DoubleBox
public import J2.Poles.TripleFour
public import J2.Sixfold.Shift
public import J2.Path.Witness

/-! # The elevenfold point and the moving light point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

def Light (E : ℕ) (P : Plane K) (t : K[X]) : Prop :=
  Bound (inward 6 1) (subst (x K) (y K+along t) P) (-↑E)

theorem Light.shift {E : ℕ} {t : K[X]} (h : Light E P t) (c : K) :
    Light E (subst (x K) (shiftY n c) P) (t-C c*X^n) := by
  unfold Light at *
  rw [subst_subst,subst_x,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,
    map_sub,map_mul,map_pow,along_X,along_C,add_assoc,sub_add_cancel]
  exact h

theorem light_center {E : ℕ} (h : Bound (inward 6 1) P (-↑E)) (β : K) :
    Light E (center β P) (C (-β)) := by
  simpa [Light,center,subst_subst] using h

abbrev Heavy (P Q R : Plane K) (β J : K) :=
  Data 4 5 6 5 12 7 P Q R (X^11*(X+C β)) J

structure Input (P Q R : Plane K) (β J : K) : Prop where
  data : Heavy P Q R β J
  nz : β ≠ 0
  light : ∃ t : K[X], t.coeff 0 = -β ∧ Light 24 P t ∧ Light 30 Q t

theorem Input.shift (h : Input P Q R β J) (hn : 0 < n) (hn' : n ≤ 7) (c : K) :
    Input (subst (x K) (shiftY n c) P) (subst (x K) (shiftY n c) Q)
      (subst (x K) (shiftY n c) R) β J := by
  obtain ⟨t,ht,hp,hq⟩ := h.light
  exact ⟨h.data.shear hn hn' c,h.nz,_,by rw [coeff_sub,coeff_C_mul_X_pow,ite_eq_right hn.ne,
    sub_zero,ht],hp.shift c,hq.shift c⟩

variable [CharZero K] [IsAlgClosed K]

theorem input (g : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩) :
    ∃ (U V R : Plane K) (β J : K), Input U V R β J := by
  have h := g.toBranch
  obtain ⟨u,v,R,J,g⟩ := Cover.full_coordinates h (γ := 7) rfl rfl
  obtain ⟨β,hβ,ht,_⟩ := Cover.orbit h
  have he := two_roots (a := 1) (b := 11) g.monic hβ g.degree
    (by have := Cover.positive_zero h; omega) (ht β rfl)
  have hg := g.translate β
  rw [he,pow_one,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_comm (X+C β)] at hg
  exact ⟨_,_,_,_,_,hg,hβ,C (-β),by simp,light_center (Cover.original_bound h.leading_left.bound u) β,
    light_center (Cover.original_bound h.leading_right.bound v) β⟩

omit [CharZero K] [IsAlgClosed K] in
theorem order (hβ : β ≠ 0) : (X^11*(X+C β)).rootMultiplicity 0 = 11 := by
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (monic_X_add_C β).ne_zero),
    order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
    rootMultiplicity_eq_zero (by simp [IsRoot,hβ]),add_zero]

theorem Input.terminal (h : Input P Q R β J) : Tie P Q 4 5 11 1 2 := by
  obtain ⟨_,_,path,_,t⟩ := (h.data.at_zero (order h.nz) (by decide)).forced
    (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

end J2.ThreeNinetyOne.Eleven
