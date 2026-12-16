module

public import J2.TwentyFold.Return
public import J2.Sixfold.Shift
public import J2.Poles.NestedSplit
public import J2.Poles.TripleHeight
public import J2.Poles.Outer
public import J2.Cover.Original

/-! # The exterior order step and the obstruction at integral width three -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles Cover

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

structure Side (P Q : Plane K) (f : K[X]) (z J : K) : Prop extends
    Poles.Face 2 3 27 3 27 P Q f J where
  zn : z ≠ 0
  order : f.rootMultiplicity z = 20

structure Input (P Q : Plane K) (f : K[X]) (z J : K) : Prop extends
    Side P Q f z J where
  hp : Original 4 1 54 P
  hq : Original 4 1 81 Q

theorem input (h : Branch P Q H z 108 2 3 81 27 4 1 27 3 20) :
    ∃ U V : Plane K, ∃ f a J, Input U V f a J ∧ Level (dir 1 5) U 54 := by
  obtain ⟨b,d,J,hb,hd,g⟩ := face_coordinates h
  obtain ⟨a,ha,ho,_⟩ := orbit h
  have hl := (Cover.level (B := 27) (g := 108) (u := 4) (v := 1) (D := 27)
    (γ := 5) rfl (by decide) h.degrees.left h.leading_left.bound).C_mul b
  exact ⟨_,_,_,a,J,⟨⟨g,ha,ho a rfl⟩,original h.minimal.keller h.leading_left.bound hb,
    original h.minimal.keller.swap h.leading_right.bound hd⟩,hl⟩

structure Outer (P : Plane K) : Prop where
  vertex : idx 0 54 ∈ P.support
  orders : ∀ ⦃w : Weight⦄ ⦃A : ℤ⦄, 0 < w 1 → w 0 ≠ 0 → w 0*54 < A →
    Top w P A → ∀ a : K, 18 ∣ (faceCol w A P).rootMultiplicity a

namespace Side
variable (h : Side P Q f z J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem shift (i : ℕ) (hi : 0 < i) (a : K) :
    Side (subst (x K) (shiftY i a) P) (subst (x K) (shiftY i a) Q) f z J :=
  ⟨h.toFace.shear a hi,h.zn,h.order⟩

theorem orders : Guides P 54 Q 81 81 ∧ Outer P := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  have ht : Tall P 54 3 (f^2) := by
    refine ⟨by decide,by decide,layer_border h.first hn _,
      not_full_of_order hn (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,h.order]; decide
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree,h.order]; decide
    · rw [natDegree_pow,h.degree]; decide
  obtain ⟨hg,ho⟩ := ht.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 81)
    h.jn (i := 132) (by decide) h.equation
  refine ⟨hg,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,show 54 = (f^2).natDegree by rw [natDegree_pow,h.degree],
      coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  intro w A hw hx ha hp a
  have hd := (ho hw hx ha hp a).2
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem qn : Q ≠ 0 := by
  intro he
  exact pow_ne_zero 3 h.monic.ne_zero (h.second.symm.trans (by rw [he,map_zero]))

theorem level (hp : Level (dir 1 1) P 54) : Level (dir 1 1) Q 81 :=
  h.orders.1.bound_at (m := 54) (n := 81) (l := 1) (by decide) (by decide)
    h.orders.2.vertex h.qn hp

end Side

theorem Input.whole (h : Input P Q f z J)
    (hp : Level (dir 1 1) (subst (x K) (shiftY 2 a) P) 54) : False := by
  have t := h.toFace.chart h.order (by decide)
  obtain ⟨_,_,path,_,tie⟩ := t.forced (by decide +kernel) (by decide : Nat.Coprime 4 3) (by decide)
  obtain ⟨u,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  have hq := (h.toSide.shift 2 (by decide) a).level hp
  exact TwentyFold.whole h.jn h.zn h.equation h.hp.bound h.hq.bound
    (a := a) (u := u) (by simpa [Level] using hp) (by simpa [Level] using hq)
    tie.first tie.second (MvPolynomial.mem_support_iff.mp t.first.mem)
    (MvPolynomial.mem_support_iff.mp t.second.mem)

end J2.TwentyFold
