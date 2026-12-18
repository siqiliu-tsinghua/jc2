module

public import J2.Axis378.Weight

/-! # The quartic folding and the cubic Jacobian source -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

structure Shape (F : Plane K) (e m n : ℕ) : Prop where
  weight : Bound (dir 3 1) F n
  height : Bound (axis 1) F m
  high : entry F e m ≠ 0
  only : ∀ i, entry F i m ≠ 0 → i = e

structure Model (F G : Plane K) (R : Polynomial K) (J : K) : Prop where
  degree : R.natDegree = 4
  jn : J ≠ 0
  source : jac F G = C J*(y K + along R)^3
  first : Shape F 2 10 16
  second : Shape G 3 15 24

variable [CharZero K]

theorem folded (h : UnitFace 2 3 21 17 4 P Q f J) (ha : A.eval 0 ≠ 0)
    (ht : Tie (translateY A P) (translateY A Q) 2 3 5 11 3)
    (ho : f.rootMultiplicity 0 = 1) :
    ∃ (F G : Plane K) (R : Polynomial K) (u : K), Model F G R u := by
  obtain ⟨R,V,b,hd,hb,hv,hr⟩ := Axis378.bend ha
  have h₁ : Bound (dir 1 1) P (↑(2*21:ℕ)) := by simpa [Level] using h.low
  have h₂ : Bound (dir 1 1) Q (↑(3*21:ℕ)) := by simpa [Level] using h.high
  have hj := chart_source (by decide : 0 < 4) h₁ h₂ h.a.grid h.b.grid h.equation (k := 3) (by decide)
  obtain ⟨hp,hu,hx⟩ := (chart_rim h.a (by decide) h₁ (by decide) (n := 10)
    (by decide) h.first h.monic.ne_zero ho).folded R
  obtain ⟨hq,hw,hy⟩ := (chart_rim h.b (by decide) h₂ (by decide) (n := 15)
    (by decide) h.second h.monic.ne_zero ho).folded R
  refine ⟨_,_,_,_,hd,neg_ne_zero.mpr (div_ne_zero h.jn (by norm_num)),fold_source R hj,
    ⟨?_,hp,hu,hx⟩,⟨?_,hq,hw,hy⟩⟩
  · exact weight h.low h.a.grid ha hb hv hr (m := 110) (by decide) (by simpa using ht.first)
  · exact weight h.high h.b.grid ha hb hv hr (m := 165) (by decide) (by simpa using ht.second)

theorem model [IsAlgClosed K] (h : Branch P Q H z 126 2 3 105 21 21 4 21 17 5) :
    ∃ (F G : Plane K) (R : Polynomial K) (u : K), Model F G R u := by
  obtain ⟨U,V,L,g⟩ := IntegralAxis.unit h (γ := 25) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 11 3) (by decide)
  obtain ⟨A,hA,rfl,rfl⟩ := IntegralThree.translate path
  exact folded g (hA.trans_ne hz) tie h₀

end J2.Axis378
