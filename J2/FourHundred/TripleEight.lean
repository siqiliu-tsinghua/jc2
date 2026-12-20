module

public import J2.FourHundred.Table
public import J2.TwoFifty.First

/-! # Paired triple orbits for the ratio three to eight -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {A B R f F : K[X]} {u z J v : K}

omit [IsAlgClosed K] in
theorem triple38 (h : EndForm 3 8 3 8 A B u (8*J)) (hj : J ≠ 0)
    (hd : R.degree < 9) (hr : R.coeff 8 = v*A.coeff 9) (ht : A ∣ B-R) :
    8*u*v^2 = -5*J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 4) rfl
  have hf : f.natDegree ≤ 1 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := t.large.low; omega
  have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 2 by omega)
  have ha : f.natDegree ≤ 2 := by omega
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.quadratic ha 0 (by decide)
  have h₃ := t.jet.quadratic ha 1 (by decide)
  norm_num [hz] at h₁ h₂ h₃
  have hs : g.coeff 3 = 40*f.coeff 1^3/81 := by
    linear_combination h₃/9 + f.coeff 1*h₂/27 + 5*f.coeff 1^2*h₁/81
  have hh := t.high hf hg rfl rfl
  norm_num [hs] at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  obtain ⟨l,hl⟩ := jet_exists 5 3 (by decide : 0 < 3) t.jet.base
  have hl₁ := hl.first_coeff (by decide)
  have hl₂ := hl.quadratic ha 0 (by decide)
  norm_num [hz] at hl₁ hl₂
  have he : l.coeff 2 = 5*f.coeff 1^2/9 := by
    linear_combination hl₂/6 + f.coeff 1*hl₁/9
  have hv := t.coefficient (j := 1) (p := 1) (w := 0) (d := 2) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  rw [he,pow_one,pow_one] at hv
  have hw : v = 5*u^5*f.coeff 1^2/9 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 t.unit)
    linear_combination -hv
  rw [hw]
  linear_combination -5*hh/8

theorem track8 (g : Routed P Q H z 3 8 35 15 35 15 5 2 5 3 3 ⟨35,5,[]⟩) : False := by
  let h := g.toBranch
  obtain ⟨U,V,R,J,d,hU,hV⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨L,κ,hp,hz⟩ := h.positions
  have hc := h.corners hp hz
  rw [show (Sieve.Edge.mk 35 15 5 2 5 3 3).corners 3 8 = [(0,[3,3,1])]
    by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ho := h.column_positions hp
  have hd := Opposite.masses_total L
  rw [hc.2] at hd
  rw [← hd] at ho
  have hv := d.vanish (i := 26) (E := 300) (F := 800) (u := 506)
    (by decide) rfl rfl (by decide) rfl (by decide)
  refine TwoFifty.two_triples_general d.toFace hU hV ho hc.2 hp.monic
    ⟨_,_,d.table.forward 120,hv⟩ (by decide) (by decide) (by decide) (by decide)
    (c := -5*J/8) (by simp [d.jn]) ?_
  intro z F v ht hF hx
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (d.toFace.chart ht (by decide)).contribution
    d.first d.second (d.toFace.centered z) (a := 13) (b := 8) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hx
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
  linear_combination (triple38 he d.jn hd hr hdiv)/8

end J2.FourHundred
