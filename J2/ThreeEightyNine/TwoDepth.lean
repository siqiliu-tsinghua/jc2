module

public import J2.ThreeEightyNine.TwoSeed
public import J2.Residue.Descent
import J2.Residue.SwitchedDelay
import J2.Approx.Power
import J2.Local.Congruence

/-! # Depth forced by the seed on the two exterior branches -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

abbrev moved2 (P : Plane K) (z c : K) := subst (x K) (shiftY 1 c) (center z P)

namespace Region

theorem unit (h : Region P 24) (hs : PowerSource P Q 54 774 (-3))
    (ht : Value P Q 24 3000 723 v) (hv : v ≠ 0) :
    Bound (inward 1 1) P (-24) := by
  rcases h.cluster.at_depth_bound (by decide : 0 < 1) (by decide) with
    hh | ⟨i,j,he,hi,hp,hl⟩
  · simpa using hh
  have hj := he.size
  have hi' := he.pos
  have hle := he.height
  have hb := he.below
  obtain ⟨w,k,_,_,hk,hd⟩ := ht.delay hv (by decide) hs (by decide)
    hi' (by omega) hle.le hp (n:=5000) (by omega) (by omega)
  have := hl w
  dsimp only at this
  rw [hk] at this
  have hjs : j ≤ 4 := by omega
  have hj' : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> norm_num at hd <;> omega

end Region

namespace Twin

theorem moved (g : Twin P Q R T f J A n) (hk : 0 < k)
    (hz : (border (left2 P)).rootMultiplicity z = k) (c : K) :
    Region (moved2 (left2 P) z c) k := by
  unfold moved2 center
  rw [subst_subst]
  simp only [subst_x,map_add,subst_y,subst_C]
  exact g.region _ (by simp [shiftY]) (by simp [shiftY,y,x]) hk hz

theorem depth (g : Twin P Q R T f J A 4) (hz : z^2 = A)
    (hm : (border (left2 P)).rootMultiplicity z = 24) :
    ∃ c, Bound (inward 3 2) (moved2 (left2 P) z c) (-72) := by
  have h := g.centered (by decide : 0 < 24) hm
  obtain ⟨v,hv,ht⟩ := g.initial (.inr rfl) hz
  rw [map_mul] at ht
  have hb := h.unit ((g.source.centered z).multiple _) ht hv
  obtain ⟨c,hc,hh⟩ := h.translate (.inr rfl) hb
  exact ⟨c,(g.moved (by decide : 0 < 24) hm c).beyond hc hh⟩

theorem depth₃ (g : Twin P Q R T f J A 3) (hz : z^2 = A)
    (hm : (border (left2 P)).rootMultiplicity z = 18) :
    ∃ c d, Bound (inward 3 1) (subst (x K) (shiftY 2 d) (moved2 (left2 P) z c)) (-54) := by
  have h := g.centered (by decide : 0 < 18) hm
  obtain ⟨v,hv,ht⟩ := g.initial (.inl rfl) hz
  rw [map_mul] at ht
  have hj := g.source.centered z
  obtain ⟨c,hc⟩ := ht.raise (k:=1) hv (by decide) (hj.multiple _) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simpa using h.small)
  have h' := ht.shift (by decide) (by decide : 0 < 1) c
  rw [map_mul] at h'
  obtain ⟨d,hd⟩ := h'.raise (k:=2) hv (by decide) ((hj.shear 1 c).multiple _) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc
  exact ⟨c,d,hd⟩

end Twin

namespace Twin

theorem integral (g : Twin P Q R T f J A 4) (hz : z^2 = A)
    (hm : (border (left2 P)).rootMultiplicity z = 24) :
    Bound (inward 1 1) (center z (left2 P)) (-24) := by
  obtain ⟨v,hv,ht⟩ := g.initial (.inr rfl) hz
  rw [map_mul] at ht
  exact (g.centered (by decide : 0 < 24) hm).unit ((g.source.centered z).multiple _) ht hv

omit [CharZero K] [IsAlgClosed K] in
theorem parity (g : Twin P Q R T f J A n) : Congruent (left2 P) 2 66 := by
  have hp : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  intro m hm
  obtain ⟨a,ha,rfl⟩ := reindex_hit hm
  have h := hp _ ha
  rw [idx_left,idx_right,wt_dir]
  rw [wt_dir] at h
  unfold Nat.ModEq
  omega

theorem even18 (h : Value P Q 18 3000 723 v) (hv : v ≠ 0) (hs : PowerSource P Q 54 774 (-3))
    (hp : Bound (inward ↑(2:ℕ) 1) P (-((↑(2:ℕ):ℤ)*↑(18:ℕ))))
    (he : Congruent P 2 66) : Bound (inward 3 1) P (-54) := by
  obtain ⟨w,l,u,hl,hl',ho,hu,ht⟩ := h.at_child hv (by decide) (by decide : 0 < 2) (by decide : 0 < 1)
    hp (n:=2000) (by decide) (by decide)
  have hj := (hs.change (by decide) (by decide : 2*18 ≤ 1*54) hp).centered w
  have hh := ht.lower hu hl hj (by omega) (by decide)
  norm_num at hh
  obtain rfl : l = 18 := by omega
  have h0 : w = 0 := by
    by_contra hw
    obtain ⟨B,D,hD,hB,_⟩ := h
    have hd := (hD.starts (by decide) hB (by decide)).front_degree
      (by decide : 0 < 2) (by decide : 0 < 1)
    rw [Nat.cast_one,hp.border_reindex] at ho
    have hne : col (front P 18 2 1) ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; omega
    obtain ⟨a,ha,hf⟩ := full_multiplicity hne hd ho
    have hn := coeff_second_power hw (by decide : 0 < 18) ha
    rw [← hf] at hn
    obtain ⟨d,hm,hd'⟩ := profile_hit (i := 1) hn
    obtain ⟨hm',ht'⟩ := mem_face_iff.mp hm
    rw [wt_inward] at ht'
    have := he d hm'
    unfold Nat.ModEq at this
    omega
  subst w
  obtain ⟨B,R,hr,hb,rfl⟩ := ht
  have hb' := hr.power_sharp hl hb (by decide) hu hj (by decide) (by decide) (by decide)
  simpa [shiftY] using Moment.ascend hp 0 hb'

theorem middle (g : Twin P Q R T f J A 4) :
    ∃ c, Bound (inward 3 1) (subst (x K) (shiftY 1 c) (left2 P)) (-54) := by
  have ho : (border (left2 P)).rootMultiplicity 0 = 18 := by have := g.origin; omega
  have h₀ := g.toThree.ray (j:=0) (i:=2) (l:=723) (by decide) (by decide)
  have h₂ := g.toThree.ray (j:=2) (i:=3) (l:=723) (by decide) (by decide)
  obtain ⟨B,hb,_⟩ := g.toThree.start 0
  have h0 : (forward T 66 0).coeff 2 = 0 := X_pow_dvd_iff.mp ⟨B,hb⟩ 2 (by decide)
  rw [forward,slice_coeff] at h0
  let G := y K^2-MvPolynomial.C A
  have hs : Sample (left2 P) (G*right2 Q) 66 3000 723 (entry (T 2) 3 65) := by
    have h := h₂.add (h₀.scale (-A))
    rw [h0,pow_zero,mul_one,map_neg,← sub_eq_add_neg,mul_zero,add_zero] at h
    exact h
  obtain ⟨w,k,v,hk,he,hw,hv⟩ := hs.pole (by decide) (by decide) g.toThree.seed
  rw [map_mul] at hw
  by_cases hn : w = 0
  · subst w
    obtain rfl : k = 18 := he.symm.trans ho
    have hi := (g.centered (by decide : 0 < 18) ho).small
    simp only [center,map_zero,add_zero,subst_id] at hi hw
    obtain ⟨c,hc⟩ := hw.raise (k:=1) hv (by decide) (g.source.multiple _) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simpa using hi)
    have h' := hw.shift (by decide) (by decide : 0 < 1) c
    rw [map_mul] at h'
    exact ⟨c,even18 h' hv ((g.source.shear 1 c).multiple _) hc (g.parity.shift (.inr (by decide)))⟩
  obtain ⟨hz,hm⟩ := g.outer w hn (he.symm ▸ hk)
  obtain rfl : k = 24 := he.symm.trans hm
  have hg : (border (center w G)).eval 0 = 0 := by
    simp [center,G,hz]
  obtain ⟨U,D,hu,hb,rfl⟩ := hw
  have := hu.factor_weight hk hb (by decide) hv (g.source.centered w) (by decide)
    (by decide : 0 < 1) (by decide : 0 < 1) (by decide) (by simpa using g.integral hz hm)
    (zoom_at_zero hg (le_refl 1) (le_refl 1))
  omega

end Twin

end J2.ThreeEightyNine.Eights
