module

public import J2.ThreeEightyFour.Sixteenths
import J2.Path.SingleOrbit
import J2.Residue.LevelZero
import J2.Residue.ReadZoom
import J2.Residue.Shifts
import J2.Residue.RootSum

/-! # The projected roots of orders six and eighteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

def Light (P Q : Plane K) : Prop :=
  ∀ {v : K} (G : Plane K), Value P (G*Q) 18 512 27 v → v = 0

omit [CharZero K] [IsAlgClosed K] in
theorem Light.shift (h : Light P Q) (hj : 1 < j) (z : K) :
    Light (subst (x K) (shiftY j z) P) (subst (x K) (shiftY j z) Q) := by
  intro v G hv
  have hw := hv.shift (by decide) (by omega : 0 < j) (-z)
  have he : subst (x K) (shiftY j (-z)) (shiftY j z) = y K := by simp [shiftY]
  rw [subst_subst,subst_x,he,subst_id,map_mul,subst_subst,subst_x,he,subst_id] at hw
  exact h _ hw

omit [CharZero K] [IsAlgClosed K] in
theorem light (hp : Bound (inward 4 1) P (-72)) (hq : Bound (inward 4 1) Q (-96)) :
    Light P Q := by
  intro v G hv
  by_contra hn
  have ht : x K^96 ∣ zoom 4 1 (G*Q) := by
    rw [map_mul,zoom_eq (m := 96) hq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := hv.zoom_min hn (by decide) (by decide) (by decide) hp ht (by decide)
  exact (by decide : ¬ 96 ≤ 1*27+4*(18-1)) this

structure Parent (i : ℕ) (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Exterior 3 4 24 3 24 i 1 P Q f J where
  choices : i = 104 ∨ i = 128
  pLevel : Level (dir 1 1) P 72
  qLevel : Level (dir 1 1) Q 96
  small : f.rootMultiplicity 0 = 6
  large : f.rootMultiplicity z = 18
  vanish : Light P Q

theorem reduce (h : Branch P Q H z 96 3 4 72 24 4 1 24 3 18) :
    ∃ (i : ℕ) (U V : Plane K) (J : K), Parent i U V (GD.unitLeading (col H)) J (z^4) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 72 24 4 1 24 3 18).corners 3 4 = [(0,[18])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hc
  have hl : L.natDegree = 18 := by rw [← Opposite.masses_total,hc.2];rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 6 := by
    rw [(h.column_positions ho).order_zero,hl]
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^4) = 18 := by
    rw [(h.column_positions ho).order (pow_ne_zero 4 h.root_ne),pow_one,hz]
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨j,hj⟩ := CommonRow.index t (z := 0) (by omega) (by omega)
  have hh := hj.mem t (l := [6,18])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,h₀⟩
        · exact ⟨z^4,h₁⟩) 2
  rw [show candidates 2 3 4 24 3 [6,18] = [104,128] by decide +kernel] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  have he : Exterior 3 4 24 3 24 j 1 _ _ _ J :=
    ⟨t,hj,rfl,by decide,⟨0,by omega,by omega⟩,by
      intro k _ hc hi
      rcases hh with rfl|rfl <;> omega⟩
  have hu := (Cover.level (u := 4) (v := 1) (B := 24) (D := 24) (γ := 5) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  have ht : Light _ _ := light (Cover.original_bound h.leading_left.bound a)
    (Cover.original_bound h.leading_right.bound b)
  obtain ⟨U,V,u,l,hp,hq⟩ := he.lower Light (fun z hj h => h.shift hj z) ht (by decide) hu
  exact ⟨j,U,V,J,u,hh,hp,hq,h₀,h₁,l⟩

omit [CharZero K] in
theorem Parent.response (h : Parent i P Q f J z) (hg : Level (dir 1 1) G 1) :
    Value (center z P) (center z (G*Q)) 54 512 27 0 := by
  classical
  have hb : (border P).natDegree = 72 := by rw [h.first,natDegree_pow,h.degree]
  have ht : AtIndex P (G*Q) 72 512 27 0 :=
    above_level (n := 97) h.pLevel (hg.mul h.qLevel)
      (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero) hb (by decide) (by decide) (by decide)
  obtain ⟨g,hs,hw⟩ := ht.root_sum (c := 1) (r := 3) (m := 24)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have h₀ := h.small
  have hz := h.large
  have hz' : z ≠ 0 := by rintro rfl;omega
  have h₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have h₂ : (0 : K) ∈ f.roots.toFinset.erase z := Finset.mem_erase.mpr ⟨hz'.symm,
    (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity 0 by omega)⟩
  have hm := Finset.add_sum_erase _ f.rootMultiplicity h₁
  have hn := Finset.add_sum_erase _ f.rootMultiplicity h₂
  rw [GD.degree_sum,h.degree,hz] at hm
  have he : (f.roots.toFinset.erase z).erase 0 = ∅ := by
    by_contra hn'
    obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr hn'
    have := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _) hw
    have := (GD.root_mem h.monic.ne_zero).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    omega
  have hv := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  have hv' := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hz] at hv'
  rw [h₀] at hv
  simp only [center,map_zero,add_zero,subst_id] at hv
  rw [← Finset.add_sum_erase _ _ h₁,← Finset.add_sum_erase _ _ h₂,he,Finset.sum_empty,
    h.vanish G hv,zero_add,add_zero] at hs
  rwa [hs] at hv'

end J2.ThreeEightyFour.Wheel
