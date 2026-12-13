module

public import J2.TwoTwentyFour.Six
public import J2.Poles.FirstGap
public import J2.Residue.Conjugate

/-! # The two conjugate triple points at (160,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open Residue Cluster Opposite GD Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem triple (h : Chart P Q 5 7 10 5 3) (hv : Value P Q 15 240 23 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 23) (b := 7) (by decide +kernel) (by decide) rfl
  exact h'.first_gap t (d := 1) (q := 5) rfl (by decide) rfl
    (by decide) rfl rfl (by decide) (by decide) rfl (by decide)
    (hv.shifts (by decide) path)

theorem split_triples (h : Chart P Q 5 7 8 3 6) (hn : Parent P 5 8 2)
    (hv : Value P Q 30 240 18 0) : False := by
  obtain ⟨H,L,t,u,g,_,ho,hl⟩ := unique_split h hn (by decide)
    (show live 5 7 8 3 2 0 1 6 = [⟨1,2,10,5,0,[3]⟩] by decide +kernel) (by decide)
  obtain ⟨z,hz,he⟩ := Cluster.realize (g.col_ne t.bp) ho (show 3 ∈ masses L by simp [hl])
  have hc := h.child t u g z he (by decide)
  have h₁ := hv.next (by decide) t.ap t.bp t.first t.second (j := 23) (M := 240)
    (by decide) (by decide)
  obtain ⟨hf,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hr : (border (focus 1 2 (5*6) P)).rootMultiplicity z = 15 := by
    rw [hp,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
      (pow_ne_zero _ hf.ne_zero)),rootMultiplicity_C,order_pow hf.ne_zero,
      unit_order (g.col_ne t.bp),he]
  have h₂ : (border (focus 1 2 (5*6) P)).natDegree = 15+15 := by
    rw [hp,natDegree_C_mul ha,natDegree_pow,hd]
  exact triple hc (AtIndex.conjugate (m := 15) h₁ (by decide) h₂
    (mirror_even t.first (by decide) (by decide) (by decide))
    (mirror_even t.second (by decide) (by decide) (by decide))
    hz hr (by decide) (by decide) (by decide))

theorem fifth (h : Branch P Q H z 32 5 7 24 8 4 1 8 3 6) : False := by
  obtain ⟨U,V,R,f,J,g⟩ := six h (by decide)
  have he : entry R 18 39 = 0 := g.vanish (E := 160) (F := 224) (u := 67)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hv := g.select (i := 18) (N := 240) (by decide) (by intro j hj; omega)
  exact split_triples g.at_six g.parent (he ▸ hv)

end J2.TwoTwentyFour
