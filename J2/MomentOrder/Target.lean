module

public import J2.MomentOrder.Sparse

/-! # Strict improvement at one center with weak inequalities at every light center -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : K[X]}
    {m n k d p q i j N E F γ E' F' : ℕ} {c : ℤ} {v z : K}

open scoped Classical

variable [CharZero K] [IsAlgClosed K]

theorem light_test (hs : Ratio P Q E F c) (hz : z ∈ (border P).roots.toFinset)
    (hk : (border P).rootMultiplicity z = k) (hp : 0 < k)
    (hc : c*k ≤ E) (hi : i+2*E < N) (hi' : 0 < i) (hw : ∀ j < i, Quiet P Q N j)
    (hl : ((E:ℤ)+i-F)*k < ((q:ℤ)+1)*E)
    (hv : Value (center z P) (y K^q*center z Q) k N i v) : v = 0 := by
  obtain ⟨B,R,hr,hb,rfl⟩ := hv
  refine centered hr hb hp (hs.centered z) hc hi hl ?_
  intro p _
  have hu := hw 0 hi' z hz p
  rw [hk] at hu
  obtain ⟨D,S,ht,hd,_⟩ := hu
  refine ⟨S,replace_factor ht hr (hd.trans hb.symm),fun j hj => ?_⟩
  have hh := hw j hj z hz p
  rw [hk] at hh
  exact Value.unique ⟨_,_,ht,hd,rfl⟩ hh (by omega)

/-- Strict saving at one marked point suffices. At every other point
the centered estimate bounds the number of tests in proportion to its
multiplicity, including the cases of equality for the constant term. -/
theorem sparse_target (hs : Ratio P Q E F c) (he : 0 < E)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hz : (border P).rootMultiplicity z = k) (hk : 0 < k)
    (hc : ∀ t : K, t ≠ z → c*(border P).rootMultiplicity t ≤ E)
    (hi : i+2*E < N) (hi' : 0 < i) (hw : ∀ j < i, Quiet P Q N j)
    (hl : d*E < (E+i-F)*k)
    (ht : ∀ q v, d ≤ q → Value (center z P) (y K^q*center z Q) k N i v → v = 0) :
    Sparse P Q m N E F i := by
  let f := border P
  let μ (t : K) := if t = z then d else (E+i-F)*f.rootMultiplicity t/E
  have hp : F ≤ E+i := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,zero_mul] at hl
    omega
  have hu : (∑ t ∈ f.roots.toFinset, μ t)*E < (E+i-F)*m := by
    rw [← hd,← GD.degree_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro t _
      by_cases hh : t = z
      · subst t
        simpa [μ,f,hz] using hl.le
      simpa [μ,hh,f] using Nat.div_mul_le_self ((E+i-F)*f.rootMultiplicity t) E
    exact ⟨z,(GD.root_mem hb.ne_zero).mpr (by omega),by simpa [μ,f,hz] using hl⟩
  refine ⟨μ,_,le_rfl,.inr ?_,?_⟩
  · have hh := Nat.add_lt_add_left hu (F*m)
    rwa [← add_mul,Nat.add_sub_of_le hp,add_comm E i,add_mul] at hh
  intro t hh q v hq hv
  by_cases h : t = z
  · subst t
    rw [hz] at hv
    exact ht _ _ (by simpa [μ] using hq) hv
  rw [show μ t = (E+i-F)*f.rootMultiplicity t/E from ite_eq_right h] at hq
  have hx := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_of_le hq)
  have hx' : ((E:ℤ)+i-F)*(f.rootMultiplicity t:ℤ) < ((q:ℤ)+1)*E := by
    zify [hp] at hx; exact hx
  exact light_test hs hh rfl ((GD.root_mem hb.ne_zero).mp hh) (hc _ h) hi hi' hw hx' hv

end J2.MomentOrder
