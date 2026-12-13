module

public import J2.Twin.Coordinates

/-! # A pair of adjacent normalized columns at weights 6 and 5 -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J : K}

structure Front (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  first : border P = base K^2
  second : border Q = base K^3
  lowP : Bound (inward 1 1) P (-10)
  lowQ : Bound (inward 1 1) Q (-15)
  innerP : border (inner 10 P) = f^2
  innerQ : border (inner 15 Q) = f^3
  jn : J ≠ 0
  eqn : localJac 20 30 P Q = C J*x K^45
  monic : f.Monic
  deg : f.natDegree = 5
  clock : ∃ S, Clock 4 5 f S 1
  zero : f.rootMultiplicity 0 = 1

namespace Front
variable (h : Front P Q f J)
include h

theorem shear {i : ℕ} (z : K) (hi : 1 < i) :
    Front (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f J := by
  obtain ⟨hp,he⟩ := inner_shift h.lowP hi z
  obtain ⟨hq,hf⟩ := inner_shift h.lowQ hi z
  have hx : border (shiftY i z) = Polynomial.X := by simp [shiftY,show i ≠ 0 by omega]
  refine ⟨?_,?_,hp,hq,he.trans h.innerP,hf.trans h.innerQ,h.jn,?_,h.monic,h.deg,h.clock,h.zero⟩
  · rw [border_subst,hx,Polynomial.comp_X,h.first]
  · rw [border_subst,hx,Polynomial.comp_X,h.second]
  · rw [localJac_subst_y,h.eqn]; simp [shiftY,x,y]

theorem innerEq : localJac 10 15 (inner 10 P) (inner 15 Q) = C J*x K^21 := by
  simpa [inner] using inward_source h.lowP h.lowQ h.eqn

theorem degree : (border P).natDegree = 20 := by
  rw [h.first,Polynomial.natDegree_pow,base_degree]

theorem ord : (border P).rootMultiplicity 0 = 10 := by
  rw [h.first,order_pow base_monic.ne_zero,base_order]

theorem chart : Chart P Q 2 3 10 5 5 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    ⟨by rw [h.first]; exact (base_monic.pow _).ne_zero,?_⟩,
    ⟨by rw [h.second]; exact (base_monic.pow _).ne_zero,?_⟩,J,h.jn,h.eqn⟩
  · rw [← row_order_zero,h.ord]
  · rw [← row_order_zero,h.second,order_pow base_monic.ne_zero,base_order]

theorem top : (border P).coeff 20 = 1 := by
  rw [← h.degree,h.first]; exact (base_monic.pow _).coeff_natDegree

variable [CharZero K] [IsAlgClosed K]

theorem pure {w : Weight} (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 20) :
    ∃ z : K, PureRow w P 20 z := by
  have hh : Orders P 20 30 5 := orders h.chart.first.ne h.chart.second.ne
    (by rw [h.ord]; decide) (by rw [h.ord,h.degree]; decide) (by decide)
    (by decide) (by rw [h.degree]; decide) h.jn (by decide) h.eqn
  have hh' : Orders (inner 10 P) 10 15 4 := orders
    (by rw [h.innerP]; exact (h.monic.pow _).ne_zero)
    (by rw [h.innerQ]; exact (h.monic.pow _).ne_zero)
    (by rw [h.innerP,order_pow h.monic.ne_zero,h.zero]; decide)
    (by rw [h.innerP,order_pow h.monic.ne_zero,h.zero,Polynomial.natDegree_pow,h.deg]; decide)
    (by decide) (by decide) (by rw [h.innerP,Polynomial.natDegree_pow,h.deg]; decide)
    h.jn (by decide) h.innerEq
  apply hh.pure_adjacent hh' rfl _ h.lowP (by decide) _ hx hy hp
  · intro i h₁ h₂ h₃ h₄
    omega
  · rw [mem_support_iff,← border_coeff,h.top]; exact one_ne_zero

theorem lower (hp : Level (dir 1 7) P 20) :
    ∃ U V, Front U V f J ∧ Level (dir 1 1) U 20 ∧ Level (dir 1 1) V 30 := by
  obtain ⟨U,V,h',hb⟩ := lower_until_one (fun A B => Front A B f J) h (by decide : 0 < 20)
    (fun z hi hw => hw.shear z hi) (fun hw => hw.pure) (by decide : 1 ≤ 7) hp
  exact ⟨U,V,h',hb,h'.chart.guide (by decide) (by decide) h'.degree hb⟩

end Front
end J2.Twin
