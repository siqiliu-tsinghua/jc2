module

public import J2.IntegralThree.Bottom
public import J2.IntegralThree.Model

/-! # The integral triple with index six at degree 304 -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open IntegralAxis

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem exclude (h : Branch P Q H z 76 3 4 57 19 19 6 19 13 3) : False := by
  obtain ⟨U,V,L,g⟩ := IntegralAxis.unit h (γ := 25) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 6 1) (by decide)
  obtain ⟨A,hA,rfl,rfl⟩ := translate path
  obtain ⟨_,_,_,_,hM⟩ := model g (hA.trans_ne hz) tie h₀ rfl (by decide) rfl
  exact impossible hM

end J2.IntegralThree
