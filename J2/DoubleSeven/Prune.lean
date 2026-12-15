module

public import J2.DoubleSeven.Followers
public import J2.DoubleSeven.Projection
public import J2.Poles.ReindexFace

/-! # Excluding the pure and thirty-twofold diagonal by projection -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

namespace Twin

theorem no_full (h : Twin P Q R f J) (hp : Top (dir 1 1) P 40)
    (hm : (faceCol (dir 1 1) 40 P).rootMultiplicity 0 = 40) : False := by
  obtain ⟨t,hd,hz⟩ := h.followed hp hm
  obtain ⟨U,V,hu,_,s⟩ := h.project (k := 3) (l := 2) (d := 13) (i := 812)
    (by decide) t.bound rfl (by decide) rfl
  change border U = faceCol (dir 3 2) 80 P at hu
  have hg : Gaps 3 (border U) := by
    rw [hu]
    exact reduced_gaps (by decide : Nat.Coprime 2 3) (by decide : (0:ℤ) < 1) rfl rfl
  have hn := t.faceCol_ne (by decide)
  rw [← hu] at hd hz hn
  have hl := s.restrict (by decide) (by decide) (fun z hne => by
    have := hg.order_bound hne
    norm_num
    omega) hz
  obtain ⟨z,_,hpos,hz'⟩ := hg.order_at_zero hn (by omega)
  have ho : 8 ∣ (border U).rootMultiplicity z := by
    rw [hu]
    exact h.guides.2.orders (by decide) (by decide) (by decide) t z
  have := Nat.le_of_dvd hpos ho
  norm_num at hl
  omega

theorem no_large (h : Twin P Q R f J) (hp : Top (dir 1 1) P 40)
    (hm : (faceCol (dir 1 1) 40 P).rootMultiplicity 0 = 32) : False := by
  obtain ⟨_,t,_,hs⟩ := h.beyond_eight (p := 1) (by decide) rfl hp hm
  obtain ⟨U,V,hu,rfl,s⟩ := h.project (k := 1) (l := 1) (d := 4) (i := 258)
    (by decide) hp.bound rfl (by decide) rfl
  let W := reindex (dir 1 1) 40 1 P
  change border W = faceCol (dir 1 1) 40 P at hu
  change Projection W V 32 288 (-2) 258 at s
  have hn := hp.faceCol_ne (by decide)
  have hd : (faceCol (dir 1 1) 40 P).natDegree = 40 := by
    simpa using (show Level (dir 1 1) P 40 from hp.bound).faceCol_degree
      h.guides.2.vertex (by decide) (by decide)
  obtain ⟨k,B,D,hk,hz,hv,he,hw⟩ := s.isolate (by decide) (by decide) (fun z hne => by
    have := Cover.two_orders hn hne
    rw [hu]
    norm_num
    omega)
  rw [hu,hm] at hz
  subst k
  have hb : Bound (inward (↑(2:ℕ)) (↑(3:ℕ))) W (-((↑(2:ℕ):ℤ)*↑(32:ℕ))) := by
    intro d hmem
    obtain ⟨e,he,rfl⟩ := reindex_hit hmem
    have ha := t.bound _ he
    rw [wt_dir] at ha
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp.bound e he)),wt_dir]
    omega
  obtain ⟨j,n,D',hj,_,hN,hv',hw'⟩ :=
    Moment.zoom_linear hv hk he (E := 32) (by decide) hw (by decide) (by decide) (by decide) hb
  obtain ⟨z,l,B',S,hl,_,_,hz',hg,hb',hr⟩ :=
    hv'.local_pole hk (by omega : j < n) hw'
  have hg' := s.source.change (by decide) (by decide) hb
  have hwt := hg.power_weight hl hb' hN hr ((hg'.multiple _).centered z)
    (by push_cast; omega)
  have htop := (hv.starts hk he (by decide)).top hb
  have hp' := hp.bound.return_face (by decide) (by decide) htop
  rw [hb.border_reindex] at hz'
  have hz'' : (faceCol (dir 3 1) 56 P).rootMultiplicity z = l :=
    (congrArg (fun f : K[X] => f.rootMultiplicity z) hp'.2).trans hz'
  have := hs z
  rw [show j = 834 by omega] at hwt
  norm_num at hwt
  omega

end Twin

end J2.DoubleSeven
