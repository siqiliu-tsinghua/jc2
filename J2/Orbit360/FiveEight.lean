module

public import J2.Orbit360.FiveEightLocal
public import J2.Path.Witness

/-! # Excluding both 36/9 profiles for the 5 to 8 route -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J x y : K}

namespace FiveEight
open GD.Double35

theorem single (h : Setup P Q R f J) (hu : Cover.Character 9 2 45 P)
    (hv : Cover.Character 9 2 72 Q) (hx : x ≠ 0) (h₀ : 0 < f.rootMultiplicity 0)
    (hz : ∀ t, t^2 = x^2 → f.rootMultiplicity t = 2)
    (hs : ∀ t, t^2 ≠ x^2 → f.rootMultiplicity t ≤ 1) : False := by
  obtain ⟨S,t⟩ := exchange h
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero x
  rw [hz x rfl] at hG
  apply Law.ne (local_value h (hz x rfl) hG (v := 0) ?_) h.jn rfl
  refine Cover.orbit_zero (t.forward 240) h.second h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hv (hu.pow 3) (by decide)
    (a := 1) (by decide) (by decide) (by decide) (by decide) hx (hz x rfl) hz ?_ (vanish h t)
  intro z he hl
  rw [show f.rootMultiplicity z = 1 by have := hs z hl; omega]
  exact silent h z

theorem two (h : Setup P Q R f J) (hu : Cover.Character 9 2 45 P)
    (hv : Cover.Character 9 2 72 Q) (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^2 ≠ y^2)
    (h₀ : f.rootMultiplicity 0 = 1)
    (hp : ∀ z, z^2 = x^2 ∨ z^2 = y^2 → f.rootMultiplicity z = 2) : False := by
  obtain ⟨S,t⟩ := exchange h
  have hf := factorization h.monic h.degree hx hy hn
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega)) hp
  have hh (z : K) (hz : z ∈ [x,-x,y,-y]) : f.rootMultiplicity z = 2 := by
    apply hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  obtain ⟨w,he,hw⟩ := (t.forward 240).gather (r := 8) (m := 9) h.second h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega)) (by decide) (by decide : 66 < 240)
    (nodup hx hy hn) (by intro z hz; rw [hh z hz]; decide) (by
      intro z hz hl
      have hr := (rootMultiplicity_pos h.monic.ne_zero).mp hz
      simp [IsRoot,hf,base,pair,sub_eq_zero] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      have hzz : z = 0 := hr.resolve_right (by
        simp only [add_eq_zero_iff_eq_neg,or_assoc]
        exact hl)
      rw [hzz,h₀]
      exact silent h 0)
  have hval (z : K) (hz : z ∈ [x,-x,y,-y]) :
      Value (center z Q) (center z (P^3)) 16 240 66 (w z) := by
    simpa only [hh z hz] using hw z hz
  have hpair (z : K) (hne : z ≠ 0) (h₁ : z ∈ [x,-x,y,-y]) (h₂ : -z ∈ [x,-x,y,-y]) :
      w z = w (-z) :=
    Cover.agree hv (hu.pow 3) (by decide) (a := 1) (by decide) (by decide)
      (by decide) (by decide) hne (neg_sq z) (hval z h₁) (hval _ h₂)
  rw [vanish h t] at he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ← hpair x hx (by simp) (by simp),← hpair y hy (by simp) (by simp)] at he
  have hc : w x+w y = 0 := by linear_combination he/2
  obtain ⟨G,hG,h₁⟩ := base_factor x y
  obtain ⟨H,hH,h₂⟩ := base_factor y x
  have hvx := local_value h (hh x (by simp)) (hf.trans hG) (hval x (by simp))
  have hvy := local_value h (hh y (by simp)) (hf.trans ((base_comm _ _).trans hH)) (hval y (by simp))
  rw [h₁] at hvx
  rw [h₂] at hvy
  obtain ⟨_,ht⟩ := h.clock
  rcases positions ht h.degree hx hy hn h₀ hp with hr|hr
  · exact hvx.incompatible hvy h.jn hr hc
  exact hvy.incompatible hvx h.jn hr ((add_comm ..).trans hc)

end FiveEight

theorem track17 {H : Plane K} {z : K} (g : Routed P Q H z 5 8 36 9 36 9 9 2 9 7 2 ⟨36,9,[]⟩) :
    False := by
  have h := g.toBranch
  obtain ⟨_,_,_,_,g,hu,hv⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,hz,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  by_cases hs : ∀ t, t^2 ≠ a^2 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1
  · exact FiveEight.single g hu hv ha h₀ hz hs
  push Not at hs
  obtain ⟨b,he,hb⟩ := hs
  have hn : b ≠ 0 := by rintro rfl; omega
  have hd := hl b hn he
  obtain ⟨L,κ,ho,_⟩ := h.positions
  have ht := h.column_positions ho
  apply FiveEight.two g hu hv ha hn he.symm (by omega)
  intro t hh
  rcases hh with hh|hh
  · exact hz t hh
  have hne : t ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hn (hh.symm.trans (by norm_num))
  rw [ht.order hne,hh,← ht.order hn]
  omega

end J2.Orbit360
