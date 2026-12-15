module

public import J2.NineBranches.Seven
public import J2.NineBranches.Eight
public import J2.Poles.NestedSplit
public import J2.Residue.ScaleZero

/-! # The two first fractional slopes at a ninefold root of the full column -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}
variable {a b e : ℕ}

structure Opening (P Q H : Plane K) (a b e : ℕ) : Prop where
  base : Chart P Q 3 4 15 4 9
  tie : Tie P Q 3 4 9 a b
  cut : Cut 3 4 15 4 9 a b 3 e
  split : Split P Q H 3 4 9 a b
  other : ∀ t : K, t ≠ 0 → (col H).rootMultiplicity t ≤ 1
  cases : (a = 3 ∧ b = 2 ∧ e = 5 ∧ (col H).rootMultiplicity 0 = 7) ∨
    (a = 13 ∧ b = 8 ∧ e = 19 ∧ (col H).rootMultiplicity 0 = 1)

theorem opening (h : Chart P Q 3 4 15 4 9) :
    ∃ z H a b e, Opening (subst (x K) (shiftY 1 z) P)
      (subst (x K) (shiftY 1 z) Q) H a b e := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 15) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 3 4 15 4 15 0 1 9 = [⟨3,2,3,5,7,[1]⟩,⟨13,8,3,19,1,[1]⟩] by decide +kernel,
    List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  obtain ⟨z,rfl,rfl⟩ := Sixfold.linear path t (by omega)
  have hs : ∀ z : K, z ≠ 0 → (col H).rootMultiplicity z ≤ 1 := by
    intro w hw
    rw [← GD.unit_order (s.col_ne t.bp),ho.order hw]
    by_contra! hx
    have hh := (Opposite.masses_mem L).mpr ⟨w^b,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
    have hl : Opposite.masses L = [1] := hL.elim (·.2.2.2.2.2) (·.2.2.2.2.2)
    simp [hl] at hh
    omega
  rcases hL with ⟨rfl,rfl,rfl,rfl,hz,_⟩|⟨rfl,rfl,rfl,rfl,hz,_⟩
  · exact ⟨z,H,_,_,_,g,t,c,s,hs,.inl ⟨rfl,rfl,rfl,hz⟩⟩
  · exact ⟨z,H,_,_,_,g,t,c,s,hs,.inr ⟨rfl,rfl,rfl,hz⟩⟩

omit [IsAlgClosed K] [CharZero K] in
theorem shape (s : Split P Q H 3 4 9 13 8) (hz : (col H).rootMultiplicity 0 = 1) :
    ∃ d : K, d ≠ 0 ∧ GD.unitLeading (col H) = X*(X^8-C d) := by
  have hn := s.col_ne (by decide)
  let f := GD.unitLeading (col H)
  have hm : f.Monic := GD.unit_monic hn
  have hd : f.natDegree = 9 := (GD.unit_degree hn).trans (s.degree (by decide))
  have h₁ : f.coeff 1 ≠ 0 := by
    have hh := GD.unit_order hn 0
    rw [hz,rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X] at hh
    rw [← show f.natTrailingDegree = 1 from hh]
    exact coeff_natTrailingDegree_ne_zero.mpr hm.ne_zero
  refine ⟨-f.coeff 1,neg_ne_zero.mpr h₁,?_⟩
  change f = _
  rw [map_neg,sub_neg_eq_add,mul_add,← pow_succ',mul_comm X (C _)]
  ext i
  by_cases hi : i = 1
  · simp [hi,coeff_X_pow]
  by_cases hi' : i = 9
  · subst i
    have h₉ : f.coeff 9 = 1 := hd ▸ hm.coeff_natDegree
    simp [h₉,coeff_X_pow]
  have hh : f.coeff i = 0 := by
    by_contra hu
    have hl := (Polynomial.le_natDegree_of_ne_zero hu).trans hd.le
    unfold f GD.unitLeading at hu
    rw [coeff_mul_C] at hu
    have hk := s.column_class (by decide) (left_ne_zero_of_mul hu)
    unfold Nat.ModEq at hk
    omega
  simp [coeff_X_pow,coeff_X,hh,Ne.symm hi,hi']

end J2.NineBranches
