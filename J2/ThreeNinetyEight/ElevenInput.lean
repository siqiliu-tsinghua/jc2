module

public import J2.ThreeNinetyEight.ExtraEleven
public import J2.RationalMinors.CrossingRamified
public import J2.DoubleTests.Grid

/-! # The ramified minor bounds at the elevenfold horizontal root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

structure Input (P Q B : Plane K) (f : K[X]) (J : K) (M : ℕ → K[X]) : Prop
    extends Face 2 3 11 7 33 P Q f J where
  fixed : f.rootMultiplicity 0 = 1
  gridP : J2.Grid P 1 4 22
  gridQ : J2.Grid Q 1 4 33
  tab : Minors.Table P Q B 66 1024 11 M
  eq : border B = border P
  cap : RationalMinors.Cap 66 704 11 11 1024 11 M

theorem input (g : Routed P Q H z 2 3 99 33 88 33 11 4 11 7 k ⟨88,11,[]⟩) :
    ∃ U V B J M, Input U V B (GD.unitLeading (col H)) J M := by
  obtain ⟨U,V,J,B,M,hf,ht,he,hc,hp,hq⟩ :=
    RationalMinors.crossing_ramified
      (W := fun U V => J2.Grid U 1 4 22 ∧ J2.Grid V 1 4 33)
      g.toBranch g.centered (by decide) (j := 3) (by decide) rfl (by decide)
      (e := 11) rfl (N := 1024) (by decide) 11 (fun a b =>
        ⟨DoubleTests.mixed_grid g.leading_left.bound (by decide) a,
          DoubleTests.mixed_grid g.leading_right.bound (by decide) b⟩)
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  exact ⟨U,V,B,J,M,hf,by omega,hp,hq,ht,he,hc⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Input.vanish (s : Input P Q B f J M) (hh : h ≤ 12) (hi : i < 1024)
    (hc : 33*h+h*h < 3*i) (hh' : 0 < h)
    (hd : X^i ∣ (principal M h).det) : (principal M h).det.coeff i = 0 := by
  apply s.cap (n := h*11+h*h*11-i) hh' hh hi (by omega) _ hd
  have hh₂ : 0 < h*h := Nat.mul_pos hh' hh'
  omega

end J2.ThreeNinetyEight.ExtraEleven
