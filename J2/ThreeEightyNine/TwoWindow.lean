module

public import J2.ThreeEightyNine.TwoArc

/-! # The sharp exterior bounds on all local contributions -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

namespace Arc

variable {w d e : K}

theorem at_mark (hs : Source P Q 36 1548 (-9)) (hv : v ≠ 0)
    (h : Value (center w P) (center w (G*Q)) 12 5000 (2*i+3*(24-1)) v)
    (hb : Bound (inward 3 1) (marks P w d e) (-36)) (hi : i ≤ 750)
    (hf : x K^(2*i+1-1446) ∣ zoom 3 1 (marks G w d e)) : False := by
  have hh := (h.shift (by decide) (by decide : 0 < 1) d).shift (by decide)
    (by decide : 0 < 2) e
  rw [map_mul,map_mul,map_mul] at hh
  have ht := hh.terminal_weight (k:=3) hv (by decide)
    (((hs.centered w).shear 1 d).shear 2 e) (by decide) (by omega) (by decide)
    (by decide) hb hf
  omega

theorem of_pair (hs : Source P Q 54 774 (-3)) (ha : Region (moved2 P z c) 24)
    (hp : Bound (inward 3 2) (moved2 P z c) (-72))
    (hw : Wide (front (moved2 P z c) 24 3 2))
    (hm : (border (focus2 (moved2 P z c))).rootMultiplicity w = 12)
    (hb : Bound (inward 3 1) (marks (focus2 (moved2 P z c)) w d e) (-36)) :
    (pair c w d e).Holds z P Q := by
  intro G i v hi hv h hq
  have hh := h.shift (by decide) (by decide : 0 < 1) c
  rw [map_mul,map_mul] at hh
  obtain ⟨s,k,t,hk,_,ht,ht',hv'⟩ := hh.at_child (a:=3) (b:=2) (n:=5000)
    hv (by decide) (by decide) (by decide) hp (by omega) (by decide)
  let B := focus2 (moved2 P z c)
  let V := zoom 3 2 (moved2 Q z c)
  let U := zoom 3 2 (moved2 G z c)
  have hj : Source B V 36 1548 (-9) :=
    ((hs.centered z).shear 1 c).change (a:=3) (b:=2) (k:=24) (by decide) (by decide) hp
  rw [map_mul (zoom 3 2)] at hv'
  change Value (center s B) (center s (U*V)) k 5000 (2*i+3*(24-1)) t at hv'
  have hf := hq.1
  rw [pair_view] at hf
  rcases ha.exhaust hp hw hm ht hk with ⟨rfl,rfl|rfl⟩|⟨rfl,hw'⟩
  · exact at_mark hj ht' hv' hb hi hf
  · have h₁ : mirror B = B := mirror_even (a:=3) (b:=2) (m:=24) hp
      (by decide) (by decide) (by decide)
    have h₂ : mirror (U*V) = U*V := by
      have fix (H : Plane K) : Residue.mirror (zoom 3 2 H) = zoom 3 2 H := by
        simp [Residue.mirror,zoom,subst_subst,show (-x K)^3 = -(x K^3) by ring]
      rw [map_mul,fix,fix]
    obtain ⟨t',ht'',hv''⟩ := hv'.opposite ht' h₁ h₂ (by decide)
    rw [neg_neg] at hv''
    exact at_mark hj ht'' hv'' hb hi hf
  · have hh' := (hq.2 hw').2
    rw [side_view] at hh'
    have hd : x K^(2*i+1-1449) ∣ center s U := by
      have h₀ := _root_.map_dvd (center s) hh'
      simpa only [map_pow,center,subst_x,U,pair] using h₀
    rw [map_mul] at hv'
    have hu := hv'.factor ht' (by decide) (hj.centered s) (by decide) (by omega) hd
    omega

end Arc

theorem Twin.arc (g : Twin P Q R T f J A 4) (hz : z^2 = A)
    (hm : (border (left2 P)).rootMultiplicity z = 24) :
    ∃ a : Arc K, a.Holds z (left2 P) (right2 Q) := by
  obtain ⟨c,hp⟩ := g.depth hz hm
  obtain ⟨v,hv,h⟩ := g.initial (.inr rfl) hz
  have hh := h.shift (by decide) (by decide : 0 < 1) c
  rw [map_mul,map_mul] at hh
  have ha := g.moved (by decide : 0 < 24) hm c
  have hs := (g.source.centered z).shear 1 c
  by_cases hw : Wide (front (moved2 (left2 P) z c) 24 3 2)
  · obtain ⟨w,d,e,hm',hb⟩ := ha.marked hs hh hv hp hw
    exact ⟨_,Arc.of_pair g.source ha hp hw hm' hb⟩
  exact ⟨_,Arc.of_quiet g.source (ha.unsplit (hs.multiple _) hh hv hp hw)⟩

end J2.ThreeEightyNine.Eights
