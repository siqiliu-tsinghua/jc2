module

public import J2.ThreeEightyFour.TwelveMask
import J2.FourClusters.Descent
import J2.Residue.ReadZoom
import J2.Residue.LevelZero
import J2.Residue.WeightedKill
import J2.Cover.Masses

/-! # Vanishing of the weighted contributions at the two light double roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {W : Plane K} {k d : ℕ}

def Masked (P Q W : Plane K) (z w : K) (k : ℕ) : Prop :=
  ∃ p : K[X], Arc (center z P) (center z Q) w p ∧
    x K^k ∣ zoom 8 1 (translateY (p+C (z+w)) W)

omit [IsAlgClosed K] [CharZero K] in
theorem Masked.zero (h : Masked P Q W z w k)
    (hd : d*k ≤ 9) (hi : i < 24+d*k)
    (hv : Value (center (z+w) P) (center (z+w) (G*W^d*Q)) 4 512 i v) : v = 0 := by
  obtain ⟨p,⟨he,hp,hq⟩,hw⟩ := h
  rw [arc_shift] at hp hq
  have ht := FourClusters.recenter_value hv (by decide)
    (f := p+C (z+w)) (by rw [eval_add,he,eval_C,zero_add])
  have hu : x K^(d*k+48) ∣ zoom 8 1 (translateY (p+C (z+w)) (G*W^d*Q)) := by
    rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,zoom_eq hq,pow_add]
    apply mul_dvd_mul _ (dvd_mul_right _ _)
    apply dvd_mul_of_dvd_right
    rw [Nat.mul_comm d k,pow_mul]
    exact pow_dvd_pow_of_dvd hw d
  by_contra hn
  have := ht.zoom_min hn (by decide) (by decide : 0 < 8) (by decide : 0 < 1) hp hu (by omega)
  omega

theorem choose_mask (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hl : Level (dir 1 1) P 32) (ht : Bound (inward 1 1) (center z P) (-24))
    (hp : zoom 1 1 (center z P) = x K^24*U)
    (ho : OddGap U 3) (hk : k = 2 ∨ k = 3) (ho' : k = 3 → OddGap U 5) :
    f.rootMultiplicity (z+z) = 2 ∧
    ∃ W : Plane K, ∃ L : K[X], Level (dir 1 1) W 2 ∧
      zoom 1 1 (center z W) = 1+x K^2*vertical L ∧
      Masked P Q W z z k ∧ Masked P Q W z (-z) k := by
  have hn : z ≠ 0 := by rintro rfl; omega
  obtain ⟨hw,he⟩ := midpoint h hz h₀ hp (ho 1 (by decide) rfl)
  obtain ⟨p,l⟩ := get_arc h hw
  obtain ⟨q,r⟩ := get_arc (z := z) (w := -z) h (by simpa using h₀)
  have hf := (pair_first hn he ht hp ho (degree_at hl z 1) l r).2
  let t := if k = 3 then p.coeff 2 else 0
  refine ⟨hw,_,_,mask_level z (p.coeff 1) (2*z*t),mask_read hn _ _,
    ⟨p,l,mask_arc rfl l.zero rfl (fun hh => by simp [t,hh]) rfl (by omega)⟩,
    ⟨q,r,mask_arc (neg_sq z) r.zero hf.symm (t := -t) ?_ (by ring) (by omega)⟩⟩
  intro hh
  have hh' := (pair_second hn he ht hp (ho' hh) (degree_at hl z) l r).2
  simp [t,hh,hh']

open scoped Classical

theorem sides (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hl : f.rootMultiplicity (z+z) = 2)
    (hw : w ∈ f.roots.toFinset) (hne : w ≠ z) : w = z+z ∨ w = 0 := by
  have hn : z ≠ 0 := by rintro rfl; omega
  obtain ⟨t,_,_,_,hf⟩ := outer_pair h hz h₀
  have hs (u : K) (hu : 0 < f.rootMultiplicity u) (huz : u ≠ z) : u = 0 ∨ u = t := by
    have he := (rootMultiplicity_pos h.monic.ne_zero).mp hu
    simpa [IsRoot,hf,sub_eq_zero,huz] using he
  have ht := (hs (z+z) (by omega) (by simpa)).resolve_left (by
    simpa [two_mul] using (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn))
  rw [ht]
  exact (hs w ((GD.root_mem h.monic.ne_zero).mp hw) hne).symm

theorem outside (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hl : f.rootMultiplicity (z+z) = 2)
    (hp : Level (dir 1 1) P 32) (hq : Level (dir 1 1) Q 48)
    (hg : Level (dir 1 1) G n) (hw : Level (dir 1 1) W 2)
    (l : Masked P Q W z z k) (r : Masked P Q W z (-z) k)
    (hd : d*k ≤ 9) (hi : 17+n+d*2 < i) (hi' : i < 24+d*k) :
    Value (center z P) (center z (G*W^d*Q)) 24 512 i 0 := by
  have hb : (border P).natDegree = 32 := by rw [h.first,natDegree_pow,h.degree]
  have ht : AtIndex P (G*W^d*Q) 32 512 i 0 :=
    above_level (γ := 1) (n := n+d*2+48) hp
      (by simpa only [Level,Nat.cast_add,add_mul,Nat.cast_one] using (hg.mul (level_pow hw d)).mul hq)
      (by rw [h.first];exact pow_ne_zero _ h.monic.ne_zero) hb (by decide) (by decide) (by omega)
  obtain ⟨g,hs,hv⟩ := ht.root_sum (c := 1) (r := 2) (m := 16)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  have hz₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  rw [Finset.sum_eq_single_of_mem z hz₁] at hs
  · have ht := hv z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rwa [hs,hz] at ht
  intro t ht htz
  have hu := hv t ((rootMultiplicity_pos h.monic.ne_zero).mp ((GD.root_mem h.monic.ne_zero).mp ht))
  rcases sides h hz h₀ hl ht htz with rfl|rfl
  · rw [hl] at hu
    exact l.zero hd hi' hu
  rw [h₀] at hu
  apply r.zero (G := G) hd hi'
  rwa [add_neg_cancel]

end J2.ThreeEightyFour.Twelve
