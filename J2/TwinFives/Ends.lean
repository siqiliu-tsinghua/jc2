module

public import J2.TwinFives.Quarter
public import J2.Twin.Triple
public import J2.Residue.ConjugatePair

/-! # Terminal alternatives for the two double and triple subconfigurations -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

open scoped Classical

structure Signal (P Q : Plane K) (i : ℕ) : Prop where
  prior : ∀ {j : ℕ} {G : Plane K} {v : K}, j < i → AtIndex P (G*Q) 10 128 j v → v = 0
  nonzero : AtIndex P Q 10 128 i 0 → False

omit [CharZero K] [IsAlgClosed K] in
theorem side (h : Face 2 3 d e 5 P Q f J) : Twin.Side P Q f J d e :=
  ⟨h.dp,h.bound,h.monic,h.degree,h.first,h.second,h.jn,h.equation⟩

omit [CharZero K] in
theorem simple_exists (hn : f ≠ 0) (hd : f.natDegree = 5)
    (hc : ∀ z, f.rootMultiplicity z ≤ 2) : ∃ z, f.rootMultiplicity z = 1 := by
  by_contra! he
  have hh (z : K) (hz : z ∈ f.roots.toFinset) : f.rootMultiplicity z = 2 := by
    have := (GD.root_mem hn).mp hz
    have := hc z
    have := he z
    omega
  have hu := GD.degree_sum f
  rw [hd,Finset.sum_congr rfl hh,Finset.sum_const,smul_eq_mul] at hu
  omega

theorem integer (h : Face 2 3 5 4 5 P Q f J)
    (hc : ∀ z, f.rootMultiplicity z ≤ 3) (hm : ∃ z, 2 ≤ f.rootMultiplicity z) :
    Signal P Q 6 ∨ Signal P Q 7 := by
  have hf := side h
  by_cases ht : ∃ z, f.rootMultiplicity z = 3
  · obtain ⟨z,hz⟩ := ht
    refine .inl ⟨fun hj hv => hf.before_six hc hv hj,fun hv => ?_⟩
    exact hf.occurs hz (v := 0) (by rw [Twin.Moment,one_mul]; exact hv) rfl
  push Not at ht
  refine .inr ⟨?_,?_⟩
  · intro j G v hj hv
    rcases (show j < 6 ∨ j = 6 by omega) with hj|rfl
    · exact hf.before_six hc hv hj
    exact hf.zero_six hc hv (fun t hh => (ht t hh).elim)
  intro hv
  obtain ⟨z,hz⟩ := simple_exists h.monic.ne_zero h.degree (by
    intro t; have := hc t; have := ht t; omega)
  obtain ⟨w,hw⟩ := hm
  have hh : f.rootMultiplicity w = 2 := by have := hc w; have := ht w; omega
  have hu := h.translate z
  have he (t : K) : (f.comp (X+C z)).rootMultiplicity t = f.rootMultiplicity (t+z) := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  apply (side hu).double hu.clock (by rw [he,zero_add,hz]) (t := w-z) (by rw [he,sub_add_cancel,hh])
    (G := 1) _ (map_one _)
  obtain ⟨B,R,hr,hr'⟩ := hv
  rw [Twin.Moment,one_mul]
  exact ⟨_,_,hr.shift z,(shift_entry hr.low (by decide) z 7).trans hr'⟩

theorem half (h : Face 2 3 15 9 5 P Q f J)
    (ho : Orbits f L 2 1) (hl : Opposite.masses L = [2])
    (hp : Cover.Character 1 2 0 P) (hq : Cover.Character 1 2 1 Q) :
    Signal P Q 22 := by
  obtain ⟨z,hz,hm,hu⟩ := ho.one_class hl
  have he (t : K) (ht : t^2 = z^2) : f.rootMultiplicity t = 2 := by
    have hn : t ≠ 0 := by
      intro e; rw [e,zero_pow (by decide)] at ht; exact pow_ne_zero _ hz ht.symm
    rw [ho.order hn,ht,← ho.order hz,hm]
  have hf := side h
  refine ⟨fun hj hv => hf.half ?_ hv hj,?_⟩
  · intro t
    by_cases hn : t = 0
    · rw [hn,ho.order_zero]; decide
    by_contra! hh
    exact hh.ne' (he t (hu t hn (by omega)))
  intro hv
  have ht := hv.recover h.first h.monic h.degree (by decide) (by decide) (by decide)
    hp hq (by decide) (a := 1) (by decide) (by decide) hz hm (by decide) he (by
      intro t hh hn
      have ht : t = 0 := by_contradiction fun he => hn (hu t he hh)
      rw [ht,ho.order_zero]
      intro v hv
      exact hf.light (i := 22) (by decide) (by decide) (by decide) 1 0 v (by simpa using hv))
  obtain ⟨g,hg,hg'⟩ := order_factor h.monic.ne_zero z
  rw [hm] at hg
  obtain ⟨A,B,R,form,hd,hr,hdiv⟩ := (h.chart hm (by decide)).contribution h.first h.second
    (h.centered z) (a := 22) (b := 3) (d := 1) (by decide +kernel) (by decide) rfl rfl
    (by decide) rfl (by decide) hg ht
  have hu := form.double hg' hd hr hdiv
  norm_num [h.jn] at hu

end J2.TwinFives
