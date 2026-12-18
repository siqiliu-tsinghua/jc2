module

public import J2.Fourteen23.Second

/-! # The six light factors have vanishing logarithmic derivative at the heavy centre -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- The light roots, counted with multiplicity, are represented by A.
The normalized clock B still contains all their distinct factors. -/
structure Light (A B : K[X]) : Prop where
  deg : A.natDegree = 6
  low : B.natDegree ≤ 7
  base : A.coeff 0 = 1
  quiet : A.coeff 1 = 0
  eqn : 23*(A*B)+2*(X*derivative A*B)-5*(X*A*derivative B)-23*A = 0

theorem LocalQuiet.light (h : LocalQuiet P Q f J) : ∃ A B : K[X], Light A B := by
  obtain ⟨A,hA,hn⟩ := order_factor h.full.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hA
  have ha : A ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have hd := h.full.degree
  rw [hA,natDegree_mul (pow_ne_zero _ X_ne_zero) ha,natDegree_X_pow] at hd
  have hz : (A*A).coeff 1 = 0 := by
    have ht := row_entry h.tied.first 2 29
    change (coeffX (angP P) 2).coeff 29 = entry (zoom 2 3 P) (3*0+2*29) 29 at ht
    rw [h.second_zero,coeff_zero,entry_zoom _ (by decide),entry,← border_coeff,h.full.first,hA,
      sq,mul_mul_mul_comm,← pow_add,show 29 = 1+(14+14) by decide,coeff_X_pow_mul] at ht
    exact ht.symm
  have hn' : A.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have h₁ : A.coeff 1 = 0 := by
    rw [mul_coeff_one] at hz
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn')
    linear_combination hz
  obtain ⟨S,hs⟩ := h.full.clock
  have hS : S.natDegree ≤ 8 := by
    by_contra! hl
    have := hs.degree (by rw [h.full.degree];decide) (by omega)
    rw [h.full.degree] at this
    omega
  have hx := (hs.at_root ((rootMultiplicity_pos hs.nz).mp
    (show 0 < f.rootMultiplicity 0 by rw [h.root];decide))).1
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr (show S.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero];exact hx)
  have hb : B ≠ 0 := fun e => hs.nonzero (by rw [hB,e,mul_zero])
  rw [hB,natDegree_mul X_ne_zero hb,natDegree_X] at hS
  have he := hs.at_factor (z := 0) (k := 14) (g := A) (by rwa [map_zero,sub_zero])
  rw [hB,derivative_mul,derivative_X,map_zero,sub_zero,map_one] at he
  norm_num at he
  let c := (A.coeff 0)⁻¹
  refine ⟨C c*A,46*B,by rw [natDegree_C_mul (inv_ne_zero hn')];omega,?_,?_,?_,?_⟩
  · simpa only [map_ofNat] using (natDegree_C_mul_le (46:K) B).trans (by omega : B.natDegree ≤ 7)
  · rw [coeff_C_mul]
    exact inv_mul_cancel₀ hn'
  · rw [coeff_C_mul,h₁,mul_zero]
  rw [derivative_mul,derivative_C,derivative_mul,derivative_ofNat]
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  linear_combination 23*C c*he

theorem Quiet.light (h : Quiet P Q R f J) : ∃ A B : K[X], Light A B :=
  h.localQuiet.light

end J2.Fourteen23
