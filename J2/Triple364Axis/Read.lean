module

public import J2.Triple364Axis.Spectrum
public import J2.Triple364Axis.Quiet

/-! # Descent of the ninth residues to the cubic cover -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open MomentOrder RatioMoment

variable [IsAlgClosed K]

namespace Setup
variable (h : Setup P Q f L J)
include h

open GD

theorem triple_cases (hl : Opposite.masses L = [3,3,3]) : False := by
  have he : border P = C 1*f^3 := by rw [h.first,map_one,one_mul]
  have test (d : ℕ) (hd : d ≤ 4) := (h.tests.vanish (N := 128) (i := 9) (d := d)
    (by decide) h.prior (by omega)).root_sum he one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  obtain ⟨w,hs,hw⟩ := test 1 (by decide)
  obtain ⟨w',hs',hw'⟩ := test 4 (by decide)
  have ht := test 0 (by decide)
  simp only [pow_zero,one_mul] at ht
  obtain ⟨v,_,hv⟩ := ht
  have hu (z : K) (hz : z ∈ f.roots.toFinset) := (rootMultiplicity_pos h.monic.ne_zero).mp
    ((root_mem h.monic.ne_zero).mp hz)
  have triple (t : K) (ht : t ∈ L.roots.toFinset) : L.rootMultiplicity t = 3 := by
    have hh := (Opposite.masses_mem L).mpr ⟨t,ht,rfl⟩
    simpa [hl] using hh
  have heavy (z : K) (hz : z ∈ f.roots.toFinset) (hn : z ≠ 0) :
      f.rootMultiplicity z = 3 := by
    have hp := (root_mem h.monic.ne_zero).mp hz
    rw [h.orbit.order hn] at hp ⊢
    exact triple _ ((root_mem h.orbit.ne).mpr hp)
  have h₀ : (0:K) ∈ f.roots.toFinset := by rw [root_mem h.monic.ne_zero,h.orbit.order_zero]; decide
  have hv₀ : w 0 = 0 := by
    have hh := hw 0 (hu 0 h₀)
    rw [h.orbit.order_zero,map_mul] at hh
    exact h.light (by decide) hh
  have hw₀ : w' 0 = 0 := by
    have hh := hw' 0 (hu 0 h₀)
    rw [h.orbit.order_zero,map_mul] at hh
    exact h.light (by decide) hh
  have hp (z : K) (hz : z ∈ f.roots.toFinset) (t : K) (ht : t ∈ f.roots.toFinset)
      (hx : t^3 = z^3) : w z = w t := by
    by_cases hn : z = 0
    · rw [hn] at hx
      rw [hn,show t = 0 by simpa using hx]
    have hn' : t ≠ 0 := fun hh => pow_ne_zero 3 hn (by rw [← hx,hh]; simp)
    have hz' := hw z (hu z hz)
    have ht' := hw t (hu t ht)
    rw [heavy _ ht hn'] at ht'
    rw [heavy _ hz hn] at hz'
    exact Cover.agree h.cp (h.cq.weight (by decide) 1) (by decide)
      (a := 1) (by decide) (by decide) (by decide) (by decide) hn hx hz' ht'
  have weight (z : K) (hz : z ∈ f.roots.toFinset) (hn : z ≠ 0) :
      w z = z*v z ∧ w' z = z^4*v z ∧ TripleLaw J (amplitude f 3 z) (v z) := by
    have hm := heavy z hz hn
    have hr := hw z (hu z hz)
    have hr' := hw' z (hu z hz)
    have hr'' := hv z (hu z hz)
    rw [hm] at hr hr' hr''
    have hh {G : Plane K} {w : K} (hw : Value (center z P) (center z (G*Q)) 9 128 9 w) :=
      (h.chart hm (by decide)).weight_value (a := 9) (b := 4)
      (by decide +kernel) (by decide) rfl rfl (by decide) hr'' hw
    exact ⟨by simpa using hh hr,by simpa using hh hr',h.law hm hr''⟩
  have hsum : ∑ z ∈ f.roots.toFinset, z^3*w z = 0 := by
    rw [← hs']
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hn : z = 0
    · simp [hn,hw₀]
    rw [(weight z hz hn).1,(weight z hz hn).2.1]
    ring
  obtain ⟨g,hg,hm,hs₀⟩ := h.orbit.representatives hp
  obtain ⟨g',hg',hm',hs₂⟩ := h.orbit.representatives (w := fun z => z^3*w z) (by
    intro z hz t ht hx
    rw [hx,hp z hz t ht hx])
  rw [← Finset.add_sum_erase _ _ h₀,hv₀,zero_add,hs₀] at hs
  rw [← Finset.add_sum_erase _ _ h₀,hv₀,mul_zero,zero_add,hs₂] at hsum
  have hg₃ : group L 3 = L.roots.toFinset := Finset.filter_true_of_mem triple
  obtain ⟨_,hc⟩ := h.clock
  refine obstruction h.orbit hl h.monic h.degree hc h.jn (w := fun t => w (g t))
    ⟨?_,?_,?_⟩
  · rw [hg₃]
    exact (mul_eq_zero.mp hs).resolve_left (by norm_num)
  · rw [hg₃,← (mul_eq_zero.mp hsum).resolve_left (by norm_num)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hg',hp _ (hm _ ht) _ (hm' _ ht) (by rw [hg,hg'])]
  rw [hg₃]
  intro t ht
  have hn : g t ≠ 0 := by
    intro hx
    apply h.orbit.nz
    have hv := (rootMultiplicity_pos h.orbit.ne).mp ((root_mem h.orbit.ne).mp ht)
    rwa [← hg t,hx,zero_pow (by decide : 3 ≠ 0)] at hv
  exact ⟨_,_,hg t,(weight _ (hm _ ht) hn).1,(weight _ (hm _ ht) hn).2.2⟩

theorem orders_four : Opposite.masses L = [4,4,1] := by
  have hn : Opposite.masses L ≠ [3,3,3] := h.triple_cases
  by_contra hx
  have hm : 3 ∈ Opposite.masses L := by
    rcases h.orders with he|he|he|he <;> first | contradiction | simp [he]
  obtain ⟨t,ht,he⟩ := (Opposite.masses_mem L).mp hm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t h.orbit.pp
  have hu : z ≠ 0 := by
    intro h₀
    apply h.orbit.nz
    have hv := (rootMultiplicity_pos h.orbit.ne).mp ((root_mem h.orbit.ne).mp ht)
    rwa [← hz,h₀,zero_pow (by decide : 3 ≠ 0)] at hv
  exact h.no_triple hn (z := z) (by rw [h.orbit.order hu,hz]; exact he)

end Setup

end J2.Triple364Axis
