module

public import J2.TwoFiftyTwo.SevenPair.Input
public import J2.TwoFiftyTwo.SevenPair.Left
public import J2.TwoFiftyTwo.SevenPair.Right
public import J2.Path.Apply
public import J2.Residue.LevelZero
public import J2.Twin.Compare

/-! # Comparison at index 33 on the two sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

namespace SevenPair
variable {p q w J : K}

theorem Parent.vanish (h : Parent P Q p q w J) (hp : Level (dir 1 2) P 28)
    (hq : Level (dir 1 2) Q 42) :
    ∃ G : Plane K, (border G).eval 0 = 1 ∧ Value (center 0 P) (center 0 (G*Q)) 14 512 33 0 := by
  obtain ⟨G,hg,hg₀,he⟩ := right h.chart h.wn
  have hv : AtIndex P (G*Q) (14+14) 512 33 0 :=
    above_level (γ := 2) (n := 43) hp (hg.mul hq) (h.upper.first.trans_ne h.upper.fn)
      (by rw [h.upper.first,h.upper.degree]) (by decide) (by decide) (by decide)
  obtain ⟨u,v,hu,hw,hv'⟩ := hv.split (by decide) (by decide) (by decide) h.pn h.wn.symm
    (by rw [map_zero,sub_zero]; exact h.upper.first)
  rw [he _ hw,add_zero] at hv'
  exact ⟨G,hg₀,hv' ▸ hu⟩

theorem Parent.down {A B : Plane K} (hu : Parent A B p q w J)
    (ht : Level (dir 1 8) A 28) (h₁ : Bound (inward 7 2) A (-98))
    (h₂ : Bound (inward 7 2) B (-147)) :
    ∃ W : Plane K, border W = 1 ∧
      AtIndex (reindex (inward 7 2) (-98) 1 A) (W*reindex (inward 7 2) (-147) 1 B)
        14 128 10 0 := by
  obtain ⟨U,V,⟨α,F,ha⟩,hs,_,_,hp,hq⟩ := hu.upper.lower_preserving
    (fun U V => Drift U V A B) (fun z hi hd => hd.pull (by omega) z)
    (.refl _ _) (by decide) ht (w := dir 0 0) (by simp)
    (d := 0) (e := 0) (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  have hU : SevenPair.Parent U V p q w J := ⟨hu.pn,hu.qn,hu.wn,hs⟩
  obtain ⟨G,hg,hv⟩ := hU.vanish hp hq
  have hc : Carry (center 0 U) (center 0 V) A B α (along F) := by
    rw [Twin.center_id]
    exact ha
  let W := test 7 2 0 α (zoom 7 2 (along F)) G
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [Twin.border_test (by decide) (by decide),hg,map_one]
  have he : test 7 2 0 α (zoom 7 2 (along F)) G = x K^0*W := by rw [pow_zero,one_mul]
  have hh := hc.descend hv (by decide) (by decide : 0 < 7) (by decide : 0 < 2)
    h₁ h₂ (n := 21) (j := 10) (L := 128) he rfl (by decide)
  exact hh

end SevenPair

theorem fourth (g : Routed P Q H z 2 3 70 14 21 7 7 2 7 5 2
    ⟨70,14,[(⟨70,14,7,1,14⟩,[7])]⟩) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨L,l,s⟩ := h.head.realize
  have hh : 14 = 7+1*l := s.rise
  have hl : l = 7 := by omega
  subst l
  obtain ⟨A,B,p,q,w,J,J',hu,ht,h₁,h₂,hf⟩ := SevenPair.input g.toBranch s
  obtain ⟨W,hw,hh'⟩ := hu.down ht h₁ h₂
  exact SevenPair.left g.toBranch hf hw hh'

end J2.TwoFiftyTwo
