module

public import J2.ThreeEightyFour.Table
public import J2.CommonRow.Power
public import J2.CommonRow.Lower
public import J2.CommonRow.Descendants
public import J2.Approx.FirstOrbit
public import J2.Approx.Lift
import J2.TwoHundred.Seven.Reverse

/-! # The common index, the square column and fourth-root errors at height sixteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Sixteenths
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z w J : K} {f F : K[X]}

variable {k i q : ℕ}

theorem reduce_choices (h : Branch P Q H z 128 2 3 112 16 8 1 16 7 k)
    (hz : (GD.unitLeading (col H)).rootMultiplicity w = k)
    (h₁ : candidates 2 2 3 16 7 [1,k] = []) :
    ∃ i ∈ candidates 2 2 3 16 7 [2,k],
    ∃ (U V : Plane K) (J : K),
      Exterior 2 3 16 7 16 i 1 U V (GD.unitLeading (col H)) J ∧
      Level (dir 1 1) U 32 ∧ Level (dir 1 1) V 48 ∧
      (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  obtain ⟨j,hj⟩ := CommonRow.index t (z := 0) hp (by omega)
  have hh := hj.mem t (l := [(GD.unitLeading (col H)).rootMultiplicity 0,k])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨w,hz⟩) 2
  have ht : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    by_contra hn
    rw [show (GD.unitLeading (col H)).rootMultiplicity 0 = 1 by omega,h₁] at hh
    contradiction
  rw [ht] at hh
  have he : Exterior 2 3 16 7 16 j 1 _ _ _ J :=
    ⟨t,hj,rfl,by decide,⟨0,hp,by omega⟩,by intro j _ hc _;omega⟩
  have hu := (Cover.level (u := 8) (v := 1) (B := 16) (D := 16) (γ := 9) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hp,hq⟩ := he.lower (fun _ _ => True) (by intros;trivial) trivial (by decide) hu
  exact ⟨j,hh,U,V,J,u,hp,hq,ht⟩

theorem reduce (h : Branch P Q H z 128 2 3 112 16 8 1 16 7 k)
    (hz : (GD.unitLeading (col H)).rootMultiplicity w = k)
    (h₁ : candidates 2 2 3 16 7 [1,k] = [])
    (h₂ : candidates 2 2 3 16 7 [2,k] = [i]) :
    ∃ (U V : Plane K) (J : K),
      Exterior 2 3 16 7 16 i 1 U V (GD.unitLeading (col H)) J ∧
      Level (dir 1 1) U 32 ∧ Level (dir 1 1) V 48 ∧
      (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
  obtain ⟨j,hj,g⟩ := reduce_choices h hz h₁
  rw [h₂,List.mem_singleton] at hj
  exact hj ▸ g

omit [CharZero K] in
theorem square (h : Exterior 2 3 16 7 16 i 1 P Q f J) (hi : i = 8 ∨ i = 40) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = 8 ∧ f = g^2 ∧ border P = g^4 := by
  have he (w : K) : 2 ∣ f.rootMultiplicity w := by
    have := h.index.dvd (by omega) w
    rcases hi with rfl|rfl <;> omega
  obtain ⟨g,hg,hf⟩ := monic_pow_of_orders h.monic (by decide : 0 < 2) he
  have hd := h.degree
  rw [hf,natDegree_pow] at hd
  exact ⟨g,hg,by omega,hf,by rw [h.first,hf,← pow_mul]⟩

theorem light (h : Exterior 2 3 16 7 16 i 1 P Q f J) (hi : i = 8 ∨ i = 40)
    (hz : f.rootMultiplicity w = 2) (hq : q < 16) (hr : PowerRow 4 P q F) :
    3 ≤ F.rootMultiplicity w := by
  have := h.index.light_power (L := 8) (m := 1) (by omega) h.toFace hz (by decide)
    rfl (by decide) (by intro d hd hd' hd'';rcases hi with rfl|rfl <;> omega)
    (by decide) (by decide) rfl hr
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem parent (h : Face 2 3 16 7 16 P Q f J) (h₀ : f.rootMultiplicity 0 = 2) (w : K) :
    Parent (center w P) 2 16 2 := by
  exact Cluster.index (D := 16) (l := [2]) h.monic.ne_zero (by decide : 0 < 2)
    one_ne_zero w (by rw [border_center,h.first,pow_comp,map_one,one_mul])
    (by simp only [List.mem_singleton];rintro _ rfl; exact ⟨0,h₀⟩)

end J2.ThreeEightyFour.Sixteenths
