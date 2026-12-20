module

public import J2.Fourteen392.FiveSites
public import J2.Fourteen392.SevenSites
public import J2.Fourteen392.Pure
public import J2.Fourteen392.Sum

/-! # 十二重点的子分解一定有两个四重根 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction Orbit360 Good

theorem Twelve.not_mixed (h : Twelve P Q f J) (hm : Mixed f) : False := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨u,hs⟩ := eight_sites hm h.monic h.degree
  obtain ⟨v,hv,hc⟩ := h.sum hm hs
  obtain ⟨O,hO⟩ := Good.over_prime K (p := 29) (by decide)
  obtain ⟨S,T,x,y,t,a,d,c,hg⟩ := h.group hm hs O
  rcases hg.shape with ⟨ht,hu⟩|⟨ht,hu⟩
  · obtain ⟨q,G,hq,hr⟩ := hg.support (n:=5) (m:=2) ht hu (by decide)
    obtain ⟨V,hV,hc⟩ := hg.reduce hv hc hq
    apply noFive hr _ hV hc
    intro i hi j hj he
    rw [position,position,div_left_inj' hq,sub_left_inj] at he
    exact hg.close.distinct (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2 he
  obtain ⟨q,G,hq,hr⟩ := hg.support (n:=7) (m:=5) ht hu (by decide)
  obtain ⟨V,hV,hc⟩ := hg.reduce hv hc hq
  exact noSeven hr hV hc

theorem Twelve.second_four (h : Twelve P Q f J) (hz : f.rootMultiplicity 0 = 4) :
    ∃ a : K, a ≠ 0 ∧ f.rootMultiplicity a = 4 := by
  by_contra! hn
  exact h.not_mixed ⟨hz,fun a ha => (h.orders a).resolve_right (hn a ha)⟩

theorem Twelve.double (h : Twelve P Q f J) :
    ∃ U V : Plane K, ∃ L : K[X], ∃ a : K, Twelve U V L J ∧
      L.rootMultiplicity 0 = 4 ∧ a ≠ 0 ∧ L.rootMultiplicity a = 4 := by
  obtain ⟨z,hz⟩ := h.four
  have hc := h.move z
  have h₀ : (f.comp (X+C z)).rootMultiplicity 0 = 4 := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  obtain ⟨a,ha,he⟩ := hc.second_four h₀
  exact ⟨_,_,_,a,hc,h₀,ha,he⟩

end J2.Fourteen392
