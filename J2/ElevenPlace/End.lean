module

public import J2.ElevenPlace.Reduction
public import J2.MomentLimit.Arc
public import J2.Poles.Switched

/-! # The common shift at a nonzero horizontal place of the elevenfold corner -/

@[expose] public section
noncomputable section
namespace J2.ElevenPlace
open Polynomial Poles Residue ElevenFive

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f W S : Polynomial K} {J z : K}

theorem contradiction (h : ElevenFive.Column P Q f J) (hp : Frame 3 P) (hq : Frame 5 Q)
    (ht : (slice P 36).eval 0 = 1) (ht' : (slice Q 60).eval 0 = 1)
    (hv : (slice P 36).natDegree = 12) (hz : z ≠ 0)
    (ho : (slice P 36).rootMultiplicity z = 12) : False := by
  obtain ⟨p,hd,hl,hw⟩ := MomentLimit.reduced_rectangle hp.box hq.box (u := 29)
    h.equation h.jn (j := 2) (by decide) ht ht' hv hz ho
    (r := 3) (s := 5) (k := 4) (d := 3) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl (by decide +kernel)
  obtain ⟨u,hu,he⟩ := reverse_translate hd
  have hz' : u.coeff 2 = 0 := MomentLimit.reverse_no_linear (by decide) hl he
  have hb : Bound (axis 0) (translateY u (angular 3 P)) (↑(3:ℕ)) :=
    hp.bound.swap_fixed hd hw he
  obtain ⟨T,ht,h₀,h₁⟩ := h.light
  obtain ⟨v,hh⟩ := hp.probe (by decide) (by decide) ht h₀ h₁ u
  obtain ⟨A,B,p,N,Z,W,ha,hf⟩ := h.extract_at hp hq hu
    (v.reflected_cubic (a := 4) (by decide) hb (hp.vertical.translateY u) hh)
  rw [hz'] at hf
  exact exclude ha hf

theorem lower (h : Principal 3 5 4 3 12 11 12 P Q f W J)
    (hs : Poly Q (P^2) 60 S) (hv : (slice Q 60).natDegree = 20)
    (hq : CornerBound (dir 1 (↑(5:ℕ))) Q 20 60)
    (hz : z ≠ 0) (ho : (slice P 36).rootMultiplicity z = 12) : False := by
  have pack {A B : Plane K} (v : Principal 3 5 4 3 12 11 12 A B f W J) :
      ElevenFive.Column A B f J :=
    ⟨v.face (by decide) (by decide) (by decide) (by decide),v.root⟩
  have hn := (pack h).pole hs
  obtain ⟨U,V,t,hy,he⟩ := h.switched_lower hs (by decide) (by decide) hv hn (by decide) hq
  have hx := t.left_of_right (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hy
  have ht := (pack t).end_form.1
  exact contradiction (pack t) ⟨⟨hx,t.poly.height⟩,ht.first⟩
    ⟨⟨hy,t.secondHeight⟩,ht.second⟩ t.poly.origin t.other_top t.top hz (he ▸ ho)

end J2.ElevenPlace
