module

public import J2.Twenty345.Seven.Range

/-! # A charge of seven survives contraction, and eight sites cannot lie over a single point -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

structure Cluster (s : Finset ι) (m : ι → ℕ) : Prop extends Small s m where
  count : num s m 0 = num s m 3+1
  total : num s m 1+7 = 2*num s m 0

theorem cluster (hs : Shape s m 5 0 5 6) : Cluster s m :=
  ⟨small hs,by rw [hs.extra,hs.triples],by rw [hs.singles,hs.extra]⟩

theorem Cluster.lower (hs : Cluster s m) : 3 ≤ num s m 3 := by
  have := hs.total
  have := hs.count
  omega

theorem Cluster.size (hs : Cluster s m) : s.card+4 = 4*num s m 3 := by
  have := hs.total
  have := hs.count
  have := hs.double
  have := counts hs.upper
  omega

theorem Cluster.locate (hs : Cluster s m) (h : Patch s x m u) :
    ∃ z ∈ s.image (red x), num (fibre s (red x) z) m 1+7 = 2*num (fibre s (red x) z) m 0 ∧
      ∀ w, w ≠ z → num (fibre s (red x) w) m 1 = 2*num (fibre s (red x) w) m 0 := by
  have hc (z) := charge h (source h (by have := hs.lower;omega)) hs.toSmall (z := z) rfl
  obtain ⟨z,hz,he⟩ : ∃ z ∈ s.image (red x), num (fibre s (red x) z) m 1+7 =
      2*num (fibre s (red x) z) m 0 := by
    by_contra! hn
    have hh : num s m 1 = 2*num s m 0 := by
      rw [← num_sum s m (red x) 1,← num_sum s m (red x) 0,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z hz => (hc z).resolve_right (hn z hz))
    have := hs.total;omega
  refine ⟨z,hz,he,fun w hw => ?_⟩
  have ht : fibre s (red x) w ⊆ s \ fibre s (red x) z := by
    intro i hi
    obtain ⟨hi,hw'⟩ := mem_fibre.mp hi
    exact Finset.mem_sdiff.mpr ⟨hi,fun hh => hw (hw'.symm.trans (mem_fibre.mp hh).2)⟩
  have hh := num_sub m ht 0
  have hx := num_sdiff m (fibre_sub s (red x) z) 0
  have := hs.extra
  specialize hc w
  omega

theorem Cluster.child (hs : Cluster s m) (h : Patch s x m u) (hu : ¬ u ∣ 7)
    (ht : t = fibre s (red x) z) (hc : num t m 1+7 = 2*num t m 0) : Cluster t m := by
  have ht' := hs.sub (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s)
  refine ⟨ht',?_,hc⟩
  have hh := balanced h hu hs.toSmall ht
  rw [ht'.sum] at hh
  omega

theorem not_eight (h : Patch s x m u) (hu : u ∣ 7) (ht : t = fibre s (red x) z) :
    t.card ≠ 8 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hc
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down ht (by omega)
  obtain ⟨V,⟨b,hb,hV⟩,hv⟩ := p.clock
  have hh := hv.map (residue A)
  rw [hV] at hh
  have hz : residue A v = 0 := hh.frobenius hb hc
  obtain ⟨w,_,r,hr,hr'⟩ := hv.unit p.distinct hV hb p.spread hc.le
  have hd : (7:ℤ) ∣ ∑ i ∈ fibre t (red y) w, sign m i := by
    apply (CharP.intCast_eq_zero_iff (ResidueField A) 7 _).mp
    rw [← map_intCast (residue A),
      hr',map_mul,hz,zero_mul]
  have hv' : (7:A) ∣ v := by
    apply dvd_trans _ (associated_mul_unit_right v r hr).symm.dvd
    rw [← hr']
    exact_mod_cast (show ((7:ℤ):A) ∣ _ from map_dvd (Int.castRingHom A) hd)
  have hu' := hu.trans hv'
  rw [he,hc,show 8-1 = 7 from rfl] at hu'
  have hj : d^7*v ∣ 1*v := by rw [one_mul];exact hu'
  have hd' : IsUnit (d^7) := isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_right p.ne).mp hj)
  rw [← residue_ne_zero_iff_isUnit,map_pow,f.small,zero_pow (by decide)] at hd'
  exact hd' rfl

end J2.Twenty345.Seven
