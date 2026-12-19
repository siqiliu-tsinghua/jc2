module

public import J2.ThreeEightyFour.Sixteenths
public import J2.CommonRow.Quartic
import J2.FourClusters.Descent
import J2.Residue.Detection
import J2.Residue.LevelZero

/-! # Both light double points contribute at order twenty-four -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i N : ℕ}

omit [IsAlgClosed K] in
theorem read_light {F : ℕ → Plane K → Plane K → Plane K} (e : Expansion 2 3 F)
    (hu : (border U).natDegree = 4) (hv : (border V).natDegree = 6)
    (hd : (border (F 0 U V)).natDegree = 3 ∨ (border (F 0 U V)).natDegree = 5)
    (ht : border T = C a) (h : AtIndex U (T*V) 4 1 0 v) :
    v = 0 ↔ a = 0 := by
  constructor
  · intro hn
    by_contra ha
    obtain ⟨p,hp,hq,he⟩ := h.read_zero (by decide) (by decide) hu
    rw [hn,zero_mul] at hq
    have hp' : p.natDegree ≤ 2 := by
      by_cases h : p = 0
      · simp [h]
      have hh := (natDegree_lt_iff_degree_lt h).mpr hp
      have := GD.degree_drop (by omega) hq (by decide)
      omega
    apply e.odd_quartic (R := C a⁻¹*p) hu hv hd
    · compute_degree;omega
    rw [map_mul,ht] at he
    convert dvd_mul_of_dvd_right he (C a⁻¹) using 1
    rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  intro ha
  rw [ha,map_zero] at ht
  apply (h.detect (R := 0) (by decide) (by decide) hu (by simp [ht]) (by simp)).2
  simp

theorem light (h : Exterior 2 3 16 7 16 i 1 P Q f J) (hi : i = 56 ∨ i = 72)
    (hz : f.rootMultiplicity z = 2) (hn : 81 ≤ N)
    (hv : Value (center z P) (center z (G*Q)) 4 N 24 v) :
    v = 0 ↔ (border G).eval z = 0 := by
  have ht : i < (2+3)*16-7 := by omega
  obtain ⟨p,he,hp,hq⟩ := h.index.light_arc (L := 8) ht h.toFace hz (by decide)
    rfl (by decide) (by intro _ _ j _ _ _ _ hj hj' hj'' _ _ _ _
                        rcases hi with rfl|rfl <;> omega)
  have hu := (arc_starts h.first h.monic.ne_zero hz he).column_degree
    (by decide : 0 < 8) (by decide : 0 < 1) hp
  have hw := (arc_starts h.second h.monic.ne_zero hz he).column_degree
    (by decide : 0 < 8) (by decide : 0 < 1) hq
  have hv' := FourClusters.recenter_value hv (by decide) he
  rw [map_mul] at hv'
  have h₁ := hv'.zoom_to (n := 48) (W := zoom 8 1 (translateY p G)*focus 8 1 6 (translateY p Q))
    (j := 0) (M := 1) (by decide) (by decide : 0 < 8) (by decide : 0 < 1) hp
    (by rw [map_mul,zoom_eq hq,mul_left_comm];rfl) rfl (by omega)
  obtain ⟨F,g,ef,et,hl⟩ := h.index.witness
  apply read_light (U := focus 8 1 4 (translateY p P)) (V := focus 8 1 6 (translateY p Q)) ef hu hw _ _ h₁
  · have hs : First (F 16 (translateY p P) (translateY p Q)) i (g.comp (X+C z)) := by
      obtain ⟨W,hw,rfl⟩ := et.eq
      refine ⟨mt comp_X_add_C_eq_zero_iff.mp et.ne,translateY p W,?_,?_⟩
      · rw [translateY,ef.move,hw,map_mul,map_pow,subst_x]
      rw [translateY,border_subst,map_add,border_y,border_along,he]
    have ho := hl.orders ht z
    rw [hz,rootMultiplicity_eq_natTrailingDegree] at ho
    rw [hs.full_degree (by decide : 0 < 8) (by decide : 0 < 1)
      (ef.focus (k := 2) (d := 0) rfl hp hq) (by omega)]
    omega
  rw [zoom_border (by decide) (by decide),translateY,border_subst,map_add,border_y,
    border_along,he,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem response (h : Exterior 2 3 16 7 16 i 1 P Q f J) (hi : i = 56 ∨ i = 72)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hg : Level (dir 1 1) G 5) (he : border G = X*(X-C z)^4) :
    ∃ v, Value (center z P) (center z (G*Q)) 24 512 24 v ∧ v ≠ 0 := by
  classical
  have hb : (border P).natDegree = 32 := by rw [h.first,natDegree_pow,h.degree]
  have ht : AtIndex P (G*Q) 32 512 24 0 :=
    above_level (n := 53) hp (hg.mul hq) (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
      hb (by decide) (by decide) (by decide)
  obtain ⟨g,hs,hw⟩ := ht.root_sum (c := 1) (r := 2) (m := 16)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have hz' : z ≠ 0 := by rintro rfl;omega
  have hz₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have h₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity 0 by omega)
  have h₂ := Finset.mem_erase.mpr ⟨hz'.symm,h₁⟩
  let S := (f.roots.toFinset.erase z).erase 0
  have hsum : ∑ t ∈ S, f.rootMultiplicity t = 2 := by
    have hu := Finset.add_sum_erase _ f.rootMultiplicity hz₁
    have hv := Finset.add_sum_erase _ f.rootMultiplicity h₂
    rw [GD.degree_sum,h.degree,hz] at hu
    unfold S
    omega
  obtain ⟨t,ht,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ t ∈ S, f.rootMultiplicity t ≠ 0 by omega)
  obtain ⟨ht₀,ht'⟩ := Finset.mem_erase.mp ht
  obtain ⟨htz,htm⟩ := Finset.mem_erase.mp ht'
  have ht₁ := (GD.root_mem h.monic.ne_zero).mp htm
  have ht₂ := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _) ht
  have ht₃ : f.rootMultiplicity t = 2 := by
    have := h.index.dvd (by omega) t
    rcases hi with rfl|rfl <;> omega
  have hs' : S = {t} := by
    have hu := Finset.add_sum_erase _ f.rootMultiplicity ht
    have hv : S.erase t = ∅ := by
      by_contra hn
      obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hh := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _) hw
      have := (GD.root_mem h.monic.ne_zero).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
      omega
    exact (Finset.insert_erase ht).symm.trans (by rw [hv];rfl)
  have hzv := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  have htv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp ht₁)
  have h₀v := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hz] at hzv
  rw [ht₃] at htv
  rw [h₀] at h₀v
  have h₀g := (light h hi h₀ (by decide) h₀v).mpr (by simp [he])
  have htg : g t ≠ 0 := fun h' =>
    (by simpa [he,ht₀,sub_ne_zero.mpr htz] using (light h hi ht₃ (by decide) htv).mp h')
  rw [← Finset.add_sum_erase _ _ hz₁,← Finset.add_sum_erase _ _ h₂,
    show (f.roots.toFinset.erase z).erase 0 = {t} from hs',Finset.sum_singleton,h₀g,zero_add] at hs
  exact ⟨_,hzv,fun hn => htg (by simpa [hn] using hs)⟩

end J2.ThreeEightyFour.Twelve
