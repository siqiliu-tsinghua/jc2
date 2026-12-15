module

public import J2.DoubleSeven.OuterStep
public import J2.OneFifty.Endgame

/-! # The twenty-fourfold group cannot split at the intermediate half step -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

namespace Outer

omit [CharZero K] [IsAlgClosed K] in
theorem power_ratio (s : Source P Q 32 288 (-2)) :
    Moment.Ratio P Q 32 288 (-2) := by
  have ho : Moment.Order P Q 32 288 (-2) := by
    obtain ⟨u,hu⟩ := s
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  simpa using (ho.power 1).as_ratio

theorem active (h : Outer P Q R f J) (h₀ : (rim P).rootMultiplicity 0 = 16)
    (hz : (rim P).rootMultiplicity z = 24) :
    ∃ V B D G, Source (rev (J2.tilt z P)) V 32 288 (-2) ∧
      Piece (rev (J2.tilt z P)) (G*V) B D 24 1024 ∧ border B = X^24 ∧
      entry D 258 23 ≠ 0 := by
  obtain ⟨V,s⟩ := h.projected
  obtain ⟨T,t,ht⟩ := s.linear
  obtain ⟨w,k,B,D,hk,_,hw,_,hv,he,hn⟩ := t.local_pole (by decide) (by decide) ht
  rw [h.border_rev] at hw
  have hw' : w ≠ 0 := by
    rintro rfl
    rw [h₀] at hw
    subst k
    simp only [center,map_zero,add_zero,subst_id] at hv
    obtain ⟨a,b,ha,hb,hl,hb',_⟩ :=
      Residue.slope (hv.starts hk he (by decide)) hk (by decide : 0 < 32)
    have hh := Moment.Ratio.linear_weight hv hk he (by decide) hn (power_ratio s.source)
      (by decide) ha hb hl hb'
    norm_num at hh
    omega
  have hwz : w = z := by
    by_contra hh
    have := three_orders (show rim P ≠ 0 from h.top.faceCol_ne (by decide))
      hw' hh (show (0:K) ≠ z from fun hh => by subst z; omega)
    rw [hw,h₀,hz,h.degree_rim] at this
    omega
  subst w
  rw [hz] at hw
  subst k
  rw [map_mul] at hv
  rw [← rev_shift h.boundP]
  exact ⟨_,_,_,_,s.source.centered z,hv,he,hn⟩

theorem reaches (h : Outer P Q R f J) (h₀ : (rim P).rootMultiplicity 0 = 16)
    (hz : (rim P).rootMultiplicity z = 24) :
    Bound (axis 0) (J2.tilt z P) 16 := by
  have h' := h.shift z
  rcases h'.to_axis ((h.rim_shift z).trans hz) (by decide) (l := 16) rfl with
    hcap|⟨_,t,hs⟩
  · exact hcap
  obtain ⟨V,B,D,G,hj,hv,he,hn⟩ := h.active h₀ hz
  have hb : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) (rev (J2.tilt z P)) (-((↑(1:ℕ):ℤ)*↑(24:ℕ))) := by
    intro d hmem
    obtain ⟨e,hem,rfl⟩ := reindex_hit hmem
    have ha := t.bound _ hem
    rw [wt_dir] at ha
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h'.boundP e hem)),wt_dir]
    omega
  have hh := hv.zoom (by decide) he (by decide) (by decide) hb
    (by decide : 1*24+1024 ≤ 2*1024)
  have hn' : entry (zoom 1 2 D) (2*258+1*23) 23 ≠ 0 := by
    rw [entry_zoom 1 (by decide : 0 < 2)]
    exact hn
  obtain ⟨a,k,B',D',hk,_,_,hk',hg,he',ht⟩ :=
    hh.local_pole (by decide) (by decide) hn'
  have hwt := hg.power_weight hk he' (by decide) ht
    (((hj.multiple _).change (by decide) (by decide) hb).centered a) (by push_cast; omega)
  have htop := (hv.starts (by decide) he (by decide)).top hb
  have hp' := h'.boundP.return_face (by decide) (by decide) htop
  rw [hb.border_reindex] at hk'
  have hk'' : (faceCol (dir 2 1) 56 (J2.tilt z P)).rootMultiplicity a = k :=
    (congrArg (fun f : K[X] => f.rootMultiplicity a) hp'.2).trans hk'
  have := hs a
  norm_num at hwt
  omega

end Outer

end J2.DoubleSeven
