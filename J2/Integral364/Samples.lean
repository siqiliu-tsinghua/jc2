module

public import J2.Integral364.Signal
public import J2.Cover.Recover
public import J2.Poles.GroupMoments

/-! # Descending the sixteenth residues along the double cover -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

open RatioMoment MomentOrder

variable [IsAlgClosed K]
theorem samples (h : Data 3 4 13 11 13 15 P Q R f J)
    (ho : Orbits f L 2 1) (hl : Opposite.masses L = [3,3])
    (ha : Cover.Character 13 2 39 P) (hb : Cover.Character 13 2 52 Q) :
    ∃ w : K → K, (∑ t ∈ L.roots.toFinset, w t) = 0 ∧
      ∀ t ∈ L.roots.toFinset, ∃ z, z^2 = t ∧ angleUnit (amplitude f 3 z^2*w t^5/J) := by
  have triple (t : K) (ht : t ∈ L.roots.toFinset) : L.rootMultiplicity t = 3 := by
    have hh := (Opposite.masses_mem L).mpr ⟨t,ht,rfl⟩
    simpa [hl] using hh
  have heavy (z : K) (hz : z ∈ f.roots.toFinset) (hn : z ≠ 0) :
      f.rootMultiplicity z = 3 := by
    have hp := (root_mem h.monic.ne_zero).mp hz
    rw [ho.order hn] at hp ⊢
    exact triple _ ((root_mem ho.ne).mpr hp)
  have hm (t : K) : f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3 := by
    by_cases he : t = 0
    · rw [he,ho.order_zero]; decide
    by_cases ht : 0 < f.rootMultiplicity t
    · exact Or.inr (heavy t ((root_mem ho.full_ne).mpr ht) he)
    omega
  have hcard : (group f 3).card ≤ 4 := by
    have ht := ho.sum (fun n => if n = 3 then 1 else 0) (by decide)
    rw [ho.order_zero,← Opposite.masses_sum L (fun n => if n = 3 then 1 else 0),
      hl,Finset.sum_boole,Nat.cast_id] at ht
    exact ht.le
  have hw := of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 546) (F' := 728) rfl rfl (by decide) (by decide : 0 < 1) 1
  have hq := quiet_group h.toFace hw hm (i := 15) (N := 128)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 1) rfl hcard (by decide) (by decide) (by decide)
    (by decide +kernel)
  have prior : ∀ j < 16, Quiet P Q 128 j := by
    simpa only [pow_one] using (fun j (hj : j < 16) => hq j (by omega))
  have ht : Control P Q 39 39 52 := by simpa only [pow_one] using hw
  have he : border P = C 1*f^3 := by rw [h.first,map_one,one_mul]
  have test := (ht.vanish (N := 128) (i := 16) (d := 0) (by decide) prior (by decide)).root_sum
    he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  simp only [pow_zero,one_mul] at test
  obtain ⟨w,hs,hv⟩ := test
  have root (z : K) (hz : z ∈ f.roots.toFinset) := (rootMultiplicity_pos h.monic.ne_zero).mp
    ((root_mem h.monic.ne_zero).mp hz)
  have h₀ : (0:K) ∈ f.roots.toFinset := by rw [root_mem h.monic.ne_zero,ho.order_zero]; decide
  have hv₀ : w 0 = 0 := by
    have hh := hv 0 (root 0 h₀)
    rw [ho.order_zero] at hh
    have hr : RationalSource P Q 39 52 11 := by
      simpa using h.toFace.source.single.denominator (show 0 < 1 by decide)
    exact ratio_light (N := 128) (i := 16) (hr.centered 0) (by decide) (l := 3) (by decide) (by decide)
      (by decide) le_rfl (W := 1) (by rwa [one_mul])
  have hp (z : K) (hz : z ∈ f.roots.toFinset) (t : K) (ht : t ∈ f.roots.toFinset)
      (hx : t^2 = z^2) : w z = w t := by
    by_cases hn : z = 0
    · rw [hn] at hx
      rw [hn,show t = 0 by simpa using hx]
    have hn' : t ≠ 0 := fun hh => pow_ne_zero 2 hn (by rw [← hx,hh]; simp)
    have hz' := hv z (root z hz)
    have ht' := hv t (root t ht)
    rw [heavy _ ht hn'] at ht'
    rw [heavy _ hz hn] at hz'
    exact Cover.agree ha hb (by decide) (a := 1) (by decide) (by decide)
      (by decide) (by decide) hn hx hz' ht'
  obtain ⟨g,hg,hu,hs₀⟩ := ho.representatives hp
  rw [← Finset.add_sum_erase _ _ h₀,hv₀,zero_add,hs₀] at hs
  refine ⟨fun t => w (g t),(mul_eq_zero.mp hs).resolve_left (by norm_num),?_⟩
  intro t ht'
  have hn : g t ≠ 0 := by
    intro hx
    apply ho.nz
    have hv := (rootMultiplicity_pos ho.ne).mp ((root_mem ho.ne).mp ht')
    rwa [← hg t,hx,zero_pow (by decide : 2 ≠ 0)] at hv
  have hw' := hv _ (root _ (hu _ ht'))
  have hq' := heavy _ (hu _ ht') hn
  rw [hq'] at hw'
  exact ⟨_,hg t,signal h.toFace hq' hw'⟩

end J2.Integral364
