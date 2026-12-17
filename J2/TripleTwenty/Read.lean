module

public import J2.TripleTwenty.Spectrum
public import J2.TripleSixteen.Spectrum
public import J2.Cover.Representatives
public import J2.Cover.Cyclic

/-! # Passing the zeroth and second residues to the triples on the double cover -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K}
    {a b c u v z t J l x₁ x₂ x₃ : K} {f L S : K[X]}
open scoped Classical

structure Model (P Q : Plane K) (f L : K[X]) (J : K) : Prop
    extends Face 3 4 4 3 20 P Q f J where
  orbit : Orbits f L 2 0
  orders : pattern L
  cp : Cover.Character 1 2 0 P
  cq : Cover.Character 1 2 0 Q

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

theorem collect (h₀ : AtIndex P Q 60 40 5 0) (h₂ : AtIndex P (y K^2*Q) 60 40 5 0) :
    ∃ w : K → K, Spectrum f L J w := by
  have he : border P = C 1*f^3 := by rw [h.first,map_one,one_mul]
  obtain ⟨w,hs,hw⟩ := h₀.root_sum he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  obtain ⟨w',hs',hw'⟩ := h₂.root_sum he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hn (z : K) (hz : z ∈ f.roots.toFinset) : z ≠ 0 := by
    rintro rfl
    have := (GD.root_mem h.monic.ne_zero).mp hz
    rw [h.orbit.order_zero] at this
    contradiction
  have hu (z : K) (hz : z ∈ f.roots.toFinset) := (rootMultiplicity_pos h.monic.ne_zero).mp
    ((GD.root_mem h.monic.ne_zero).mp hz)
  have hv (z : K) (hz : z ∈ f.roots.toFinset) (ht : f.rootMultiplicity z ≠ 3) : w z = 0 :=
    h.low (U := 1) ((GD.root_mem h.monic.ne_zero).mp hz) ht (by simpa using hw z (hu z hz))
  have hp (z : K) (hz : z ∈ f.roots.toFinset) (t : K) (ht : t ∈ f.roots.toFinset)
      (hx : t^2 = z^2) : w z = w t := by
    have hg : f.rootMultiplicity t = f.rootMultiplicity z := by
      rw [h.orbit.order (hn _ ht),h.orbit.order (hn _ hz),hx]
    have ht' := hw t (hu t ht)
    rw [hg] at ht'
    exact Cover.agree h.cp h.cq (by decide) (a := 1) (by decide) (by decide)
      (Nat.mul_pos (by decide) ((GD.root_mem h.monic.ne_zero).mp hz))
      (by decide) (hn _ hz) hx (hw z (hu z hz)) ht'
  have hsum : ∑ z ∈ f.roots.toFinset, z^2*w z = 0 := by
    rw [← hs']
    apply Finset.sum_congr rfl
    intro z hz
    have hr := hw z (hu z hz)
    have hr' := hw' z (hu z hz)
    by_cases ht : f.rootMultiplicity z = 3
    · rw [ht] at hr hr'
      have hh := (h.chart ht (by decide)).weight_value (a := 5) (b := 4)
        (by decide +kernel) (by decide) rfl rfl (by decide) hr hr'
      simpa using hh.symm
    rw [hv z hz ht,mul_zero,h.low ((GD.root_mem h.monic.ne_zero).mp hz) ht hr']
  obtain ⟨g,hg,hm,hs₀⟩ := h.orbit.zero_sum hs hp
  obtain ⟨g',hg',hm',hs₂⟩ := h.orbit.zero_sum hsum (by
    intro z hz t ht hx
    rw [hx,hp z hz t ht hx])
  have ho (t : K) (ht : t ∈ L.roots.toFinset) :
      f.rootMultiplicity (g t) = L.rootMultiplicity t := by
    rw [h.orbit.order (hn _ (hm _ ht)),hg]
  have hl (t : K) (ht : t ∈ L.roots.toFinset) (ht' : t ∉ group L 3) : w (g t) = 0 := by
    apply hv _ (hm _ ht)
    rw [ho _ ht]
    exact mt (mem_group (by decide : 0 < 3)).mpr ht'
  refine ⟨fun t => w (g t),?_,?_,?_⟩
  · rw [← hs₀]
    exact Finset.sum_subset (Finset.filter_subset _ _) hl
  · rw [← hs₂]
    refine (Finset.sum_subset (Finset.filter_subset _ _) (f := fun t => t*w (g t))
      (fun t ht hx => by rw [hl t ht hx,mul_zero])).trans ?_
    apply Finset.sum_congr rfl
    intro t ht
    rw [hg',hp _ (hm _ ht) _ (hm' _ ht) (by rw [hg,hg'])]
  intro t ht
  have hh := hm t (Finset.mem_filter.mp ht).1
  have hh' := (ho t (Finset.mem_filter.mp ht).1).trans (Finset.mem_filter.mp ht).2
  have hwg := hw (g t) (hu _ hh)
  rw [hh'] at hwg
  exact ⟨_,hg t,TripleSixteen.weights h.toFace hh' hwg⟩

theorem impossible (h₀ : AtIndex P Q 60 40 5 0)
    (h₂ : AtIndex P (y K^2*Q) 60 40 5 0) : False := by
  obtain ⟨_,ha⟩ := h.collect h₀ h₂
  obtain ⟨_,hc⟩ := h.clock
  exact obstruction h.orbit h.orders h.monic h.degree hc h.jn ha

end Model

end J2.TripleTwenty
