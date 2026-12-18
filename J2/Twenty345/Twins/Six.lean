module

public import J2.Twenty345.Twins.Ends
public import J2.Twenty345.Poles

/-! # The degree-six identity for a pair of balanced fibres -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {w : ResidueField A} {B : Polynomial A}

theorem Grid.pole (g : Grid s x m z w) {r : ResidueField A} (p : Reduced s (red x) m r) :
    ∃ U : Polynomial (ResidueField A), U.natDegree ≤ 4 ∧ U.coeff 4 = 3 ∧
      (X-C z)^5 ∣ U*((X-C w)^5*part s (red x) m 0) - C r := by
  have hc : (fibre s (red x) z).card = 5 := shape_card g.left
  have hs : ∑ i ∈ fibre s (red x) z, sign m i = 5*3 := by
    rw [shape_sum g.left]
    decide
  obtain ⟨U,hu,he,hd⟩ := p.pole z (image_of_card (by omega)) 3 hs
  rw [g.sites,sites_fibre,hc] at hd
  rw [hc] at hu he
  exact ⟨U,by omega,by simpa using he,hd⟩

variable {F : Type*} [Field F]

structure Six (G : Polynomial F) (z w : F) : Prop where
  ne : z ≠ w
  monic : G.Monic
  degree : G.natDegree = 6
  left : (z-w)*(derivative G).eval z + G.eval z = 0
  right : (w-z)*(derivative G).eval w + G.eval w = 0
  clock : ∃ (U V : Polynomial F) (r : F), U.natDegree ≤ 4 ∧ V.natDegree ≤ 4 ∧
    U.coeff 4 = V.coeff 4 ∧ r ≠ 0 ∧
    derivative G*((X-C z)^5*(X-C w)^5) - (U*(X-C w)^5+V*(X-C z)^5)*G = C r

theorem Grid.six [CharP (ResidueField A) 5] (g : Grid s x m z w) (h : Halves s x m u B) :
    Six (part s (red x) m 0) z w := by
  have hg := Halves_six h g
  obtain ⟨r,p⟩ := h.patch.reduce h.scale (by omega)
  have f := g.swap h.shape
  have hd : (part s (red x) m 0).natDegree = 6 := by rw [part_degree,hg]
  refine ⟨g.ne,part_monic ..,hd,g.ends h,f.ends h,?_⟩
  obtain ⟨U,hu,hu',h₁⟩ := g.pole p
  obtain ⟨V,hv,hv',h₂⟩ := f.pole p
  have hh : ClockReduction.sites s (red x) =
      (X-C z)^5*(X-C w)^5*part s (red x) m 0 := by
    rw [← sites_sdiff _ (fibre_sub s (red x) z),g.sites,sites_fibre,shape_card g.left]
    ring
  refine ⟨U,V,-r,hu,hv,hu'.trans hv'.symm,neg_ne_zero.mpr p.nonzero,?_⟩
  rw [map_neg]
  exact pair_clock g.ne g.nonzero f.nonzero (by omega) (by omega)
    (by omega) h₁ h₂ (h.patch.extra_dvd h.scale p hh)

end J2.Twenty345.Twins
