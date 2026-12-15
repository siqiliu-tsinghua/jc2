module

public import J2.Sixteen.Cases
public import J2.GD.Flux.PowerFirst
public import J2.GD.Flux.Apply

/-! # The thirteenth power of the inverse eighth root determines the first correction -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

open GD

omit [IsAlgClosed K] in
theorem bound_orders (h : Orbits f L 5 1) (hl : fifthOrders (Opposite.masses L)) :
    ∀ z, f.rootMultiplicity z ≤ 2 := by
  intro z
  by_cases hz : z = 0
  · rw [hz,h.order_zero]; decide
  rw [h.order hz]
  by_contra! hn
  have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.ne).mpr
    (show 0 < L.rootMultiplicity (z^5) by omega),rfl⟩
  rcases hl with hl|hl <;> simp [hl] at hh <;> omega

theorem first_order (h : Face 2 3 4 14 16 P Q f J) (hl : ∀ z, f.rootMultiplicity z ≤ 2) :
    FirstOrder f (coeffX P 1) 2 := by
  intro z
  have hm : X^(2*f.rootMultiplicity z) ∣ X*coeffX (center z P) 1 := by
    rcases (show f.rootMultiplicity z = 0 ∨ f.rootMultiplicity z = 1 ∨
        f.rootMultiplicity z = 2 by have := hl z; omega) with hz|hz|hz
    · simp [hz]
    · obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced
        (a := 3) (b := 2) (by decide +kernel) (by decide) rfl
      obtain ⟨u,rfl,rfl⟩ := Sixfold.linear path t (by decide)
      rw [hz]
      apply order_one (by decide : 1 < 2*1)
      have hh := weaken (u := 1) (v := 1) t.first (by decide) (by decide)
      simpa [shiftY,subst_subst,add_assoc] using hh.subst (bound_x _ _)
        (bound_shiftY (n := 1) (by decide) (-u))
    obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced
      (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    rw [hz]
    exact order_one (by decide : 3 < 2*2) t.first
  obtain ⟨T,hT⟩ := hm
  refine ⟨T.comp (X-C z),?_⟩
  have hw := congrArg (fun g : K[X] => g.comp (X-C z)) hT
  rw [center_first,mul_comp,X_comp,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,
    comp_X,mul_comp,pow_comp,X_comp] at hw
  exact hw

theorem primitive (h : Face 2 3 4 14 16 P Q f J) (hl : ∀ z, f.rootMultiplicity z ≤ 2)
    (hb : Bound (dir (-1) 6) P 192) :
    ∃ A, A.natDegree ≤ 52 ∧ X*coeffX P 1 = f*theta 13 4 f A := by
  obtain ⟨U,hu⟩ := power_first (E := 8) (F := 12) (d := 1) (l := 6) (m := 13)
    (by decide) (by decide : 0 < 2) (by decide) (by decide) (by decide)
    h.monic.ne_zero h.first (first_order h hl) h.jn h.equation
  let A := -2*U
  have he : X*coeffX P 1 = f*theta 13 4 f A := by
    rw [hu,theta_eq]
    norm_num [A,derivative_mul]
    ring
  refine ⟨A,?_,he⟩
  by_contra! hn
  have ha : A ≠ 0 := fun e => by rw [e,natDegree_zero] at hn; omega
  obtain ⟨ht,hd⟩ := theta_degree (m := 13) (n := 4) h.monic.ne_zero ha
    (by rw [h.degree]; omega)
  have hp : (coeffX P 1).natDegree ≤ 32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffX_coeff]
    by_contra hm
    have := hb _ (MvPolynomial.mem_support_iff.mpr hm)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  have hh := (natDegree_mul_le (p := X) (q := coeffX P 1))
  rw [he,natDegree_mul h.monic.ne_zero ht,hd,h.degree,natDegree_X] at hh
  omega

end J2.Sixteen
