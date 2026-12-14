module

public import J2.TwoFiftyFive.Triple.Classify
public import J2.TwoFiftyFive.Triple.Lift

/-! # The residue system and the third-order lift are incompatible -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι R : Type*} [Field K] [CommRing R] {A : ValuationSubring K}
    {s t : Finset ι} {x y : ι → A} {m : ι → ℕ} {a b d u η : A}

variable [CharP (ResidueField A) 11] {α β : A} {w v : ResidueField A}

theorem Problem.errors_small
    (p : Problem t (red y) m (residue A α) (residue A β) w v)
    (hs : Shape t m 4 1 0 4) (hc : (part t y m 3).coeff 3 = 0)
    (hη : residue A η = 0) :
    let T := (part t y m 3).coeff
    let D := (part t y m 2).coeff
    let G := (part t y m 0).coeff
    IsUnit (T 0) ∧ ∀ z ∈ errors (T 2) (T 1) (T 0) (D 0) (G 3) (G 2) (G 1) (G 0) β η,
      residue A z = 0 := by
  have ht : (part t (red y) m 3).coeff 3 = 0 := by
    rw [red,part_coeff,hc,map_zero]
  obtain ⟨hb,h₂,h₁,h₀,hw⟩ := p.centered ht
  have hL : part t (red y) m 1 = 1 := as_one (part_monic ..) ((part_degree ..).trans hs.singles)
  have hT := as_quart (part_monic t (red y) m 3) ((part_degree ..).trans hs.triples)
  have hG := as_quart (part_monic t (red y) m 0) ((part_degree ..).trans hs.extra)
  have hD := as_linear (part_monic t (red y) m 2) ((part_degree ..).trans hs.doubles)
  rw [hT,hD,hG,hL,h₂,h₁,ht,h₀,map_zero C,add_zero] at hw
  obtain ⟨hC,he,hf,hg,hh⟩ := residue_quart p.source hw
  simp only [red,part_coeff] at hC he hf hg hh h₂ h₁ h₀
  refine ⟨(residue_ne_zero_iff_isUnit _).mp hC,?_⟩
  simp only [errors,List.forall_mem_cons]
  simp [hη,h₂,h₁,h₀,he,hf,hg,hh,hb,map_ofNat]

theorem impossible (h : Distribution s m) (g : Configuration s x (sign m) u 11)
    {a' b' c' : K} (hp : Powers s (A.subtype ∘ x) m a' b' c')
    (hb : num s m 3 = 3 → b' = 0) : False := by
  obtain ⟨z,y,a,d,α,β,w,v,ha,hd,p,hc,hl,he⟩ := selection h g hp hb
  obtain ⟨hs,hβ⟩ := p.exceptional
  have hα := hl.resolve_right (fun h => zero_ne_one (hβ.symm.trans (by rw [h,map_one])))
  rw [hα] at he
  rw [hs.triples] at hc
  obtain ⟨b,η,o⟩ := exterior h g hd ha rfl hs
  obtain ⟨hu,hz⟩ := p.errors_small hs hc o.small
  apply no_lift o.ne o.small o.divides hz
  intro R _ _ _ φ ht
  exact o.lift hd hs hc g he hu φ ht

end J2.TwoFiftyFive.Triple
