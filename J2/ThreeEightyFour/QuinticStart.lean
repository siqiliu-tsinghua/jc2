module

public import J2.ThreeEightyFour.Sixteenths
import J2.Path.SingleOrbit
import J2.Sixfold.Shift
import J2.Poles.NestedSplit
import J2.Local.Terminal

/-! # The simple roots and the terminal slope at the fivefold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

structure Parent (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 5 6 8 7 8 P Q f J where
  lp : Level (dir 1 1) P 40
  lq : Level (dir 1 1) Q 48
  hp : Bound (inward 3 2) P (-75)
  hq : Bound (inward 3 2) Q (-90)
  origin : f.rootMultiplicity 0 = 5
  light : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

omit [IsAlgClosed K] [CharZero K] in
private theorem move_level (h : Level (dir 1 1) P m) (z a : K) :
    Level (dir 1 1) (subst (x K) (shiftY 1 a) (center z P)) m :=
  (h.subst (bound_x _ _) (bound_center (by simp) z)).subst
    (bound_x _ _) (bound_shiftY (by simp) a)

omit [IsAlgClosed K] [CharZero K] in
private theorem multiplicity (f : K[X]) (z w : K) :
    (f.comp (X+C z)).rootMultiplicity w = f.rootMultiplicity (w+z) := by
  rw [rootMultiplicity_eq_natTrailingDegree,rootMultiplicity_eq_natTrailingDegree,
    comp_assoc,add_comp,X_comp,C_comp,map_add,add_assoc]

theorem reduce (h : Branch P Q H z 64 5 6 56 8 8 1 8 7 5) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Parent U V f J := by
  obtain ⟨hz,hs⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨i,hi⟩ := CommonRow.index t (z := z^8) (by omega) (by omega)
  have he : Exterior 5 6 8 7 8 i 1 _ _ _ J :=
    ⟨t,hi,rfl,by decide,⟨z^8,by omega,by omega⟩,by intro j _ hc _; omega⟩
  have hu := (Cover.level (u := 8) (v := 1) (B := 8) (D := 8) (γ := 9) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hp,hq⟩ := he.lower (fun _ _ => True) (by intros;trivial) trivial (by decide) hu
  have ht := u.toFace.chart hz (by decide)
  obtain ⟨R,T,a',b',d,e,path,hc,tie,cut,he|⟨hl,W,sp,hm⟩⟩ := ht.resolve
  · have hh := cut.critical_eq he hc.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique cut.ap cut.coprime (by decide : Nat.Coprime 3 2) (by omega)
    obtain ⟨c,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
    refine ⟨_,_,_,_,shear_face (u.toFace.translate (z^8)) (by decide : 0 < 1) c,
      move_level hp _ _,move_level hq _ _,tie.first,tie.second,?_,?_⟩
    · rwa [multiplicity,zero_add]
    · intro w hw
      rw [multiplicity]
      exact hs _ (by simpa)
  · have par := Cluster.index (P := center (z^8) U) (D := 8) (l := [5])
      u.monic.ne_zero (by decide : 0 < 5) one_ne_zero (z^8)
      (by rw [border_center,u.first,pow_comp,map_one,one_mul])
      (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨z^8,hz⟩)
    obtain ⟨L,ho,hm⟩ := Cluster.split hc (transfer par path.border_eq.1)
      (grid_one _) (grid_one _) tie cut hl sp hm
    rw [show live 5 6 8 7 (GD.common 8 [5]) 0 1 5 = [] by decide +kernel] at hm
    contradiction

end J2.ThreeEightyFour.Quintic
