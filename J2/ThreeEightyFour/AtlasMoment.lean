module

public import J2.ThreeEightyFour.AtlasPositive
import J2.Residue.LevelZero
import J2.Residue.ReadZoom
import J2.Residue.Shifts
import J2.Residue.RootSum

/-! # The first vanishing moment at the root of multiplicity twenty-four -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

open scoped Classical

omit [CharZero K] in
theorem two_sites (hm : f.Monic) (hn : f.natDegree = m+n) (hz : f.rootMultiplicity z = m)
    (hw : n ≤ f.rootMultiplicity w) (hzw : z ≠ w) (hp : 0 < m) (hq : 0 < n) :
    f.rootMultiplicity w = n ∧ f.roots.toFinset = {z,w} := by
  classical
  have h₁ := (GD.root_mem hm.ne_zero).mpr (hp.trans_eq hz.symm)
  have h₂ : w ∈ f.roots.toFinset.erase z := Finset.mem_erase.mpr ⟨hzw.symm,
    (GD.root_mem hm.ne_zero).mpr (hq.trans_le hw)⟩
  have hu := Finset.add_sum_erase _ f.rootMultiplicity h₁
  have hv := Finset.add_sum_erase _ f.rootMultiplicity h₂
  rw [GD.degree_sum,hn,hz] at hu
  have he : (f.roots.toFinset.erase z).erase w = ∅ := by
    by_contra hn'
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn'
    have := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _) hx
    have := (GD.root_mem hm.ne_zero).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    omega
  refine ⟨by omega,?_⟩
  rw [← Finset.insert_erase h₁,← Finset.insert_erase h₂,he]
  rfl

omit [CharZero K] in
/-- At the axis the shear is undone before using the order bound. -/
theorem Remaining.response (h : Remaining P Q f a b J)
    (ht : AtIndex P R 64 2048 i 0)
    (hr : x K^n ∣ zoom 4 1 (subst (x K) (shiftY 2 (-b)) R))
    (hn : i+60 < n) (hn' : n ≤ 1900) :
    Value (center a P) (center a R) 48 2048 i 0 := by
  classical
  obtain ⟨hw,hf⟩ := two_sites (m := 24) (n := 8) h.face.monic h.face.degree
    h.heavy h.small h.an (by decide) (by decide)
  obtain ⟨g,hs,hg⟩ := ht.root_sum (c := 1) (r := 2) (m := 32)
    (by rw [map_one,one_mul,h.face.first]) one_ne_zero h.face.monic h.face.degree
    (by decide) (by decide) (by omega)
  have hv := hg 0 ((rootMultiplicity_pos h.face.monic.ne_zero).mp (by omega))
  have hv' := hg a ((rootMultiplicity_pos h.face.monic.ne_zero).mp (by rw [h.heavy]; decide))
  rw [h.heavy] at hv'
  rw [hw] at hv
  simp only [center,map_zero,add_zero,subst_id] at hv
  have h₀ : g 0 = 0 := by
    by_contra nz
    have ht' := hv.shift (by decide) (by decide : 0 < 2) (-b)
    have := ht'.zoom_min (a := 4) (b := 1) (m := 16) nz (by decide) (by decide) (by decide) h.left.low hr (by omega)
    omega
  rw [hf,Finset.sum_pair h.an,h₀,add_zero] at hs
  rwa [hs] at hv'

omit [CharZero K] in
theorem Remaining.moment (h : Remaining P Q f a b J) :
    Value (center a P) (center a Q) 48 2048 34 0 := by
  apply h.response (n := 96) _ _ (by decide) (by decide)
  · exact above_level h.left.top h.right.top
      (by rw [h.face.first]; exact pow_ne_zero _ h.face.monic.ne_zero)
      (by rw [h.face.first,natDegree_pow,h.face.degree]) (by decide) (by decide) (by decide)
  rw [zoom_eq (m := 96) h.right.low]
  exact dvd_mul_right _ _

end J2.ThreeEightyFour.Atlas
