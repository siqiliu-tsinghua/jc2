module

public import J2.TwentyEight352.Spectrum
public import J2.TripleSixteen.Spectrum
public import J2.Cover.Representatives
public import J2.Cover.Recover

/-! # The quadratic weight gives equal contributions along every orbit -/

@[expose] public section
noncomputable section
namespace J2.TwentyEight352
open Polynomial Residue Poles GD GD.Triples
open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b u v z t J l x₁ x₂ : K} {f L S : K[X]}

structure Model (P Q : Plane K) (f L : K[X]) (J : K) : Prop
    extends Face 3 4 4 3 28 P Q f J where
  orbit : Orbits f L 4 0
  orders : pattern L
  cp : Cover.Character 3 4 0 P
  cq : Cover.Character 3 4 0 Q

namespace Model

variable [CharZero K] [IsAlgClosed K] (h : Model P Q f L J)
include h

omit [IsAlgClosed K] in
theorem small : TripleSixteen.SimpleOrTriple f := by
  intro z hz
  by_cases ha : z = 0
  · rw [ha,h.orbit.order_zero]; decide
  rw [h.orbit.order ha] at hz ⊢
  exact simple h.orders hz

theorem low (hz : 0 < f.rootMultiplicity z) (hn : f.rootMultiplicity z ≠ 3)
    (hw : Value (center z P) (center z (U*Q)) (3*f.rootMultiplicity z) 40 5 v) :
    v = 0 := by
  rw [show f.rootMultiplicity z = 1 by have := h.small z hn; omega] at hw
  exact TripleSixteen.simple h.toFace le_rfl hw

theorem collect (h₂ : AtIndex P (y K^2*Q) 84 40 5 0) :
    ∃ w : K → K, Spectrum f L J w := by
  have he : border P = C 1*f^3 := by rw [h.first,map_one,one_mul]
  obtain ⟨w,hs,hw⟩ := h₂.root_sum he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hn (z : K) (hz : z ∈ f.roots.toFinset) : z ≠ 0 := by
    rintro rfl
    have := (GD.root_mem h.monic.ne_zero).mp hz
    rw [h.orbit.order_zero] at this
    contradiction
  have hu (z : K) (hz : z ∈ f.roots.toFinset) := (rootMultiplicity_pos h.monic.ne_zero).mp
    ((GD.root_mem h.monic.ne_zero).mp hz)
  obtain ⟨g,hg,hm,hs₀⟩ := h.orbit.zero_sum hs (by
    intro z hz t ht hx
    have hh : f.rootMultiplicity t = f.rootMultiplicity z := by
      rw [h.orbit.order (hn _ ht),h.orbit.order (hn _ hz),hx]
    have ht' := hw t (hu t ht)
    rw [hh] at ht'
    exact Cover.agree h.cp (h.cq.weight (by decide) 2) (by decide) (a := 3)
      (by decide) (by decide) (Nat.mul_pos (by decide) ((GD.root_mem h.monic.ne_zero).mp hz))
      (by decide) (hn _ hz) hx (hw z (hu z hz)) ht')
  have ho (t : K) (ht : t ∈ L.roots.toFinset) :
      f.rootMultiplicity (g t) = L.rootMultiplicity t := by
    rw [h.orbit.order (hn _ (hm _ ht)),hg]
  refine ⟨fun t => w (g t),?_,?_⟩
  · rw [← hs₀]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hne
    apply h.low ((GD.root_mem h.monic.ne_zero).mp (hm _ ht)) _ (hw _ (hu _ (hm _ ht)))
    rw [ho _ ht]
    exact mt (mem_group (by decide : 0 < 3)).mpr hne
  obtain ⟨D,R,hR,_⟩ := prepared (by rw [h.first]; exact h.monic.pow _ : (border P).Monic)
    (by rw [h.first,natDegree_pow,h.degree] : (border P).natDegree = 84)
    (by decide) (by decide : 0 < 40) Q
  have h₀ : AtIndex P Q 84 40 5 (entry R 5 83) := ⟨D,R,hR,rfl⟩
  obtain ⟨v,_,hv⟩ := h₀.root_sum he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  intro t ht
  have hh := hm t (Finset.mem_filter.mp ht).1
  have hh' := (ho t (Finset.mem_filter.mp ht).1).trans (Finset.mem_filter.mp ht).2
  have hwg := hw (g t) (hu _ hh)
  have hvg := hv (g t) (hu _ hh)
  rw [hh'] at hwg hvg
  have hval := (h.chart hh' (by decide)).weight_value (a := 5) (b := 4)
    (by decide +kernel) (by decide) rfl rfl (by decide) hvg hwg
  exact ⟨_,_,hg t,by simpa using hval,TripleSixteen.weights h.toFace hh' hvg⟩

theorem impossible (h₂ : AtIndex P (y K^2*Q) 84 40 5 0) : False := by
  obtain ⟨_,ha⟩ := h.collect h₂
  obtain ⟨_,hc⟩ := h.clock
  exact obstruction h.orbit h.orders h.monic h.degree hc h.jn ha

end Model

end J2.TwentyEight352
