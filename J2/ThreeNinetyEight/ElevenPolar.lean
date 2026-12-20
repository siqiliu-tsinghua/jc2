module

public import J2.ThreeNinetyEight.ElevenTip
import J2.Small360.Angle
import J2.Orbit363.Angular

/-! # Centering the first amplitude and forcing the second global moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363

structure Stage (P Q G W : Plane K) (Z Y : K[X]) (z a θ J Λ : K) : Prop where
  tip : Tip P Q W Z Y z a J Λ
  weight : WeightAt G W z a θ
  polar : Polar Z Y θ J Λ
  second : Leading P Q G 2 2 0

namespace Input
variable (s : Input P Q B f J M) (e : Quint f A z)
include s e

theorem base (ht : Tip P Q W Z Y z a J Λ) (hg : WeightAt G W z a θ)
    (hn : ¬Amplitude Z Y 0) (j : ℕ) (hj : j%4 = 2) : ¬Leading P Q G j 0 0 := by
  intro h
  have ha := s.amplitude e hg ht (by decide) (.inl (by decide)) (by simpa using hj) h
  exact hn (by simpa using ha)

theorem linear (ht : Tip P Q W Z Y z a J Λ) (hg : WeightAt G W z a θ)
    (ha : Amplitude Z ((X+C θ)*Y) 0) (j : ℕ) (v : K) (hm : Leading P Q G j 1 v) :
    v = 0 :=
  s.transfer e hg ht (by decide) (.inl (by decide)) (by simpa using ha) hm

theorem stage {T : K[X]} (he : f = (X-C z)^5*T) (hu : T.eval z ≠ 0) :
    ∃ G W Z Y a θ, Stage P Q G W Z Y z a θ J (T.eval z) := by
  obtain ⟨W,Z,Y,a,ht⟩ := s.tip (e.order rfl) he
  by_cases h₀ : Amplitude Z Y 0
  · obtain ⟨G,hg⟩ := weight_at e.nz a 0 W
    have h := s.early e hg ht (k := 2) (by decide) (.inl (by decide))
    obtain ⟨h₁,h₂⟩ := s.degenerate hg.toRank (by
      intro j i v hi hm
      have hm' : Mark P Q (y K^j*G^0) i v := by simpa using hm
      by_cases hi' : i = 12
      · subst i
        exact s.transfer e hg ht (p := 0) (by decide) (.inl (by decide))
          (by simpa using h₀) hm'
      exact h (by decide : 0 ≤ 2) (by omega) hm')
      (fun _ _ hv => h (by decide) (by decide) hv)
      (fun _ _ _ hi hv => h (by decide) (by omega) hv)
    have hl := s.amplitude e hg ht (p := 1) (j := 0) (by decide) (.inl (by decide))
      (by decide) h₁
    exact ⟨_,_,_,_,_,_,ht,hg,⟨ht.form,s.jn,hu,by simpa using hl⟩,h₂⟩
  have hd : 0 < Z.natDegree := by rw [ht.form.da]; decide
  obtain ⟨u,h₁⟩ := Small360.amp_exists hd Y
  obtain ⟨v,h₂⟩ := Small360.amp_exists hd (X*Y)
  have hn : u ≠ 0 := fun he => h₀ (he ▸ h₁)
  let θ := -v/u
  have hl : Amplitude Z ((X+C θ)*Y) 0 := by
    have h := h₂.add (h₁.scale θ)
    rwa [← add_mul,show v+θ*u = 0 by rw [div_mul_cancel₀ _ hn,add_neg_cancel]] at h
  obtain ⟨G,hg⟩ := weight_at e.nz a θ W
  have hd := s.seven hg.toRank (s.early e hg ht (by decide) (.inl (by decide)))
    (s.skew hg.grid) (s.base e ht hg h₀) (s.linear e ht hg hl)
  exact ⟨_,_,_,_,_,_,ht,hg,⟨ht.form,s.jn,hu,hl⟩,hd⟩

theorem alone (hn : ∀ t, f.rootMultiplicity t ≠ 2) : False := by
  obtain ⟨T,hT,hu⟩ := order_factor s.monic.ne_zero z
  rw [e.order rfl] at hT
  obtain ⟨G,W,Z,Y,a,θ,ht,hg,pp,h₂⟩ := s.stage e hT hu
  have ha := s.amplitude e hg ht (by decide) (.inr hn) (by decide) h₂
  apply pp.impossible ha
  by_cases h₀ : Amplitude Z Y 0
  · exact .inl h₀
  obtain ⟨j,hj,h₃⟩ := s.twelve hg.toRank
    (s.early e hg ht (by decide) (.inr hn)) (s.skew hg.grid) (s.base e ht hg h₀)
    (s.linear e ht hg pp.first)
    (fun _ _ h => s.transfer e hg ht (by decide) (.inr hn) ha h)
  exact .inr (s.amplitude e hg ht (by decide) (.inr hn) (by omega) h₃)

end Input

end J2.ThreeNinetyEight.ExtraEleven
