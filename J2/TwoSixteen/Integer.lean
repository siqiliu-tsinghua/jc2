module

public import J2.Poles.DoubleTerminal
public import J2.Cluster.Normalized
public import J2.Cover.Orbit

/-! # The three integral splittings of the conjugate triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem double_end (h : Chart P Q 2 3 9 6 2) (hv : Value P Q 4 120 13 0) : False := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 13 3) (by decide)
  exact t.double_terminal h' (d := 1) rfl (by decide) rfl
    (hv.shifts (by decide) path) (by decide)

/-- All three integer profiles have a double root. Its contribution is
isolated even if the simple root is at the origin. -/
theorem integer (h : Chart P Q 2 3 18 9 3) (t : Tie P Q 2 3 3 3 1)
    (u : Cut 2 3 18 9 3 3 1 9 6) (g : Split P Q H 2 3 3 3 1)
    (hz : (col H).rootMultiplicity z = 2) (hv : Value P Q 6 240 25 0) : False := by
  have hc := h.child t u g z hz (by decide)
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 13) (M := 120)
    (by decide) (by decide)
  obtain ⟨B,W,hw,he⟩ := hh
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w =
      2*(unitLeading (col H)).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero]
  have hz' : (unitLeading (col H)).rootMultiplicity z = 2 := (unit_order (g.col_ne t.bp) z).trans hz
  have hz'' : (border B).rootMultiplicity z = 4 := by rw [hx,hz']
  have hv' := hw.select hz'' (by decide) (by decide) (by decide : 13+2*(2*9) < 120)
    (h.focus_source t u) (by
      intro w hw _
      rw [hx]
      have ht := Cover.two_orders hm.ne_zero hw
      rw [hz',hd] at ht
      constructor <;> omega)
  rw [he] at hv'
  exact double_end hc hv'

end J2.TwoSixteen
