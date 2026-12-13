module

public import J2.ThreeFives.QuadraticRow

/-! # A homogeneous obstruction on a degree-twelve angular polynomial -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

def obstruction (e : ℕ) (f Z : Polynomial K) (u a b : K) :=
  (e:Polynomial K)*f*GD.theta e 5 Z f +
    X^12*(C u*f^2+X*correction e a b f)

structure Test (r : ℕ) (f Z : Polynomial K) (u a b : K) : Prop where
  degree : Z.natDegree ≤ 12
  vanish : X^17 ∣ obstruction r f Z u a b

def Active (Z : Polynomial K) (u a b : K) := Z ≠ 0 ∨ u ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0

structure Case (r s : ℕ) (f g : Polynomial K) (J : K) : Prop extends Pure r s J f g where
  witness : ∃ (Z : Polynomial K) (u a b : K), Test r f Z u a b ∧ (a ≠ 0 ∨ b ≠ 0)

variable [CharZero K]

theorem reduced (h : Layers r s J u L b d f g (flow r 0 v f) (flow s 0 v g) H I) :
    Case r s f g J := by
  have p := h.pure
  have ht := h.axis.parameter (by have := p.left; omega) p.f0
  have ha := correction_nonzero h.ln ht
  obtain ⟨Z,hZ,hz⟩ := solution p h.rows.residual_eq (residual_degree v h.dF h.dH)
    (residual_degree v h.dG h.dI)
  refine ⟨p,Z,2*(r:K)^2*u,5*(v^2-v*d),5*d^2,⟨hZ,?_⟩,
    ha.imp (mul_ne_zero (by norm_num)) (mul_ne_zero (by norm_num))⟩
  obtain ⟨Q,hq⟩ := flow_residual h
  refine ⟨5*Q,?_⟩
  simp only [obstruction,correction,map_mul,map_ofNat,map_pow,map_sub,map_natCast] at hq ⊢
  linear_combination 5*X^11*hq - (r:Polynomial K)*f*hz

theorem Layers.case (h : Layers r s J u L b d f g F G H I) : Case r s f g J := by
  obtain ⟨G,I,h,hz⟩ := h.normalize
  obtain ⟨v,rfl,rfl⟩ := h.first hz
  exact reduced h

theorem angular [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 56 r s 40 16 8 3 8 5 5) (hrs : r+s = 7) :
    ∃ (f g : Polynomial K) (J : K), Case r s f g J := by
  obtain ⟨P,Q,a,c,L,d,J,g⟩ := model h hrs
  obtain ⟨_,_,_,_,_,_,_,_,h'⟩ := g.layers h.degrees.one_lt h.degrees.lt hrs
  exact ⟨_,_,_,h'.case⟩

end J2.ThreeFives
