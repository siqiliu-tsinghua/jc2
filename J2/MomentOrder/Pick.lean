module

public import J2.MomentOrder.Separate

/-! # The first nonzero local coefficient of a column of arbitrary multiplicity -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical

/-- All moments of degrees less than d vanish at indices less than i. -/
def Initial (P Q B : Plane K) (m N i d : ℕ) : Prop :=
  ∀ q < d, ∃ S, Piece P (y K^q*Q) B S m N ∧ ∀ j < i, entry S j (m-1) = 0

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Initial.probes (h : Initial P Q B m N (i+1) d)
    (g : Piece P (y K^d*Q) B R m N) (hj : j ≤ i) :
    ∀ p ≤ d, Probe P (y K^p*Q) (border B) m N j
      (if p = d then entry R j (m-1) else 0) := by
  intro p hp
  rcases hp.eq_or_lt with rfl|hl
  · exact ⟨_,_,g,rfl,(ite_eq_left rfl).symm⟩
  obtain ⟨S,hs,he⟩ := h p hl
  exact ⟨_,_,hs,rfl,by rw [ite_eq_right hl.ne,he _ (by omega)]⟩

theorem Readings.live {a : K → ℕ → K}
    (h : Readings P Q f N i d a) (hm : 0 < m) (hi : i < N)
    (g : Probe P (y K^d*Q) f m N i v) (hn : v ≠ 0) :
    ∃ z ∈ f.roots.toFinset, ∃ p ≤ d, a z p ≠ 0 := by
  by_contra! hx
  apply hn
  rw [← h.sum hm hi (v := v) (g := X^d) (by simpa using g) (by simp)]
  refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun p hp => ?_
  rw [hx _ hz _ (Nat.le_of_lt_succ (Finset.mem_range.mp hp)),mul_zero]

/-- At the first index visible at any point, take a sufficiently high
centered moment. All earlier coefficients vanish at this same point. -/
theorem pick (h : Piece P (y K^d*Q) B R m N) (hm : 0 < m) (hi : i < N)
    (h₀ : Initial P Q B m N (i+1) d) (hn : entry R i (m-1) ≠ 0) :
    ∃ (z : K) (k j q : ℕ) (D S : Plane K), 0 < k ∧ k ≤ m ∧
      (border P).rootMultiplicity z = k ∧ j ≤ i ∧ q ≤ d ∧ (d+1)*k ≤ (q+1)*m ∧
      Piece (center z P) (y K^q*center z Q) D S k N ∧ border D = X^k ∧
      Initial (center z P) (center z Q) D k N j q ∧ entry S j (k-1) ≠ 0 := by
  choose! a ha using (fun j hj => readings (h₀.probes h (j := j) hj) hm (by omega))
  let f := border B
  let live (j : ℕ) := ∃ z ∈ f.roots.toFinset, ∃ p ≤ d, a j z p ≠ 0
  have hex : ∃ j, live j := ⟨i,(ha i le_rfl).live hm hi ⟨_,_,h,rfl,rfl⟩ hn⟩
  let j := Nat.find hex
  have hj : j ≤ i := Nat.find_min' hex ((ha i le_rfl).live hm hi ⟨_,_,h,rfl,rfl⟩ hn)
  obtain ⟨z,hz,p,hp,hl⟩ := (show live j from Nat.find_spec hex)
  have ht : ∑ t ∈ f.roots.toFinset, f.rootMultiplicity t = m := by
    rw [GD.degree_sum,h.monic.border_degree]
  have hk (t : K) (ht : t ∈ f.roots.toFinset) : 0 < f.rootMultiplicity t :=
    (GD.root_mem h.monic.border_ne).mp ht
  have hw (g : K[X]) (hg : g.natDegree < d) :
      (∑ t ∈ f.roots.toFinset, ∑ p ∈ Finset.range (d+1),
        (g.comp (X+C t)).coeff p*a j t p) = 0 := by
    refine (ha j hj).sum hm (by omega) (Probe.zero_poly (fun p hp => ?_) hg) hg.le
    simpa only [ite_eq_right hp.ne] using h₀.probes h hj p hp.le
  obtain ⟨t,ht',q,hq,hv,he⟩ := proportional ht hk hz hp hl hw
  have hk' := hk t ht'
  have hkm : f.rootMultiplicity t ≤ m := (order_le_degree f t).trans_eq h.monic.border_degree
  obtain ⟨D,S,hS,hD,hs⟩ := ha j hj t ht' q hq
  have ho : (border P).rootMultiplicity t = f.rootMultiplicity t := by
    have hst := hS.starts hk' hD (by omega)
    rw [rootMultiplicity_eq_natTrailingDegree,← border_center]
    exact hst.2
  refine ⟨t,_,j,q,D,S,hk',hkm,ho,hj,hq,he,hS,hD,?_,hs.trans_ne hv⟩
  intro r hr
  obtain ⟨U,V,hU,hu,_⟩ := ha j hj t ht' r (by omega)
  have hw' := replace_factor hU hS (hu.trans hD.symm)
  refine ⟨V,hw',fun n hn => ?_⟩
  rw [Value.unique ⟨D,V,hw',hD,rfl⟩ (ha n (by omega) t ht' r (by omega)) (by omega)]
  by_contra hh
  exact Nat.find_min hex hn ⟨t,ht',r,by omega,hh⟩

end J2.MomentOrder
