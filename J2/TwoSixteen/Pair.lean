module

public import J2.TwoSixteen.Triple
public import J2.Residue.Conjugate
public import J2.Cluster.Unique

/-! # Two vanishing coefficients at the same conjugate point -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem pair (h : Chart P Q 2 3 12 5 6) (hn : Parent P 2 12 2)
    (hx : Value P Q 12 240 16 0) (hy : Value Q (P^3) 18 240 39 0) : False := by
  obtain ⟨H,L,t,u,g,h₀,ho,hl⟩ := unique_split h hn (by decide)
    (show live 2 3 12 5 2 0 1 6 = [⟨1,2,18,9,0,[3]⟩] by decide +kernel) (by decide)
  obtain ⟨z,hz,hz'⟩ := Cluster.realize (g.col_ne t.bp) ho (show 3 ∈ masses L by simp [hl])
  have hc := h.child t u g z hz' (by decide)
  have h₁ := hx.next (by decide) t.ap t.bp t.first t.second (j := 25) (M := 240)
    (by decide) (by decide)
  have h₂ := hy.next_power (by decide) t.ap t.bp t.first t.second (j := 59) (M := 240)
    (by decide) (by decide)
  have hm := mirror_even t.first (by decide) (by decide) (by decide)
  have hm' := mirror_even t.second (by decide) (by decide) (by decide)
  obtain ⟨hf,hd,⟨α,ha,hp⟩,⟨β,hb,hq⟩⟩ := g.normalized t
  have hz'' := (unit_order (g.col_ne t.bp) z).trans hz'
  have hr : (border (focus 1 2 (2*6) P)).rootMultiplicity z = 6 := by
    rw [hp,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
      (pow_ne_zero _ hf.ne_zero)),rootMultiplicity_C,order_pow hf.ne_zero,hz'']
  have hs : (border (focus 1 2 (3*6) Q)).rootMultiplicity z = 9 := by
    rw [hq,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hb)
      (pow_ne_zero _ hf.ne_zero)),rootMultiplicity_C,order_pow hf.ne_zero,hz'']
  have h₃ : (border (focus 1 2 (2*6) P)).natDegree = 6+6 := by
    rw [hp,natDegree_C_mul ha,natDegree_pow,hd]
  have h₄ : (border (focus 1 2 (3*6) Q)).natDegree = 9+9 := by
    rw [hq,natDegree_C_mul hb,natDegree_pow,hd]
  have he : mirror (focus 1 2 (2*6) P^3) = focus 1 2 (2*6) P^3 := by rw [map_pow,hm]
  have hv := AtIndex.conjugate (m := 6) h₁ (by decide) h₃ hm hm' hz hr (by decide)
    (by decide) (by decide)
  have hw := AtIndex.conjugate (m := 9) h₂ (by decide) h₄ hm' he hz hs (by decide)
    (by decide) (by decide)
  rw [map_pow] at hw
  exact triple hc hv hw

end J2.TwoSixteen
