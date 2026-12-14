module

public import J2.TwoFiftyFive.Triple.Factors

/-! # Centered monic systems for the finite residue-field calculation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial ClockReduction

open scoped Classical

variable {ι F : Type*} [Field F] {s : Finset ι} {m : ι → ℕ}
    {x : ι → F} {n d l g : ℕ} {a b c u : F}

def line (r : F) (p : Bool) : Polynomial F := if p then X-C r else 1

structure System (n d l g : ℕ) (p : Bool) (T D L G : Polynomial F) (r u c : F) : Prop where
  mt : T.Monic
  md : D.Monic
  ml : L.Monic
  mg : G.Monic
  dt : T.natDegree = n
  dd : D.natDegree = d
  dl : L.natDegree = l
  dg : G.natDegree = g
  center : T.coeff (n-1) = 0
  source : u ≠ 0
  ne : c ≠ 0
  eqn : bracket T D L G = C u
  phase : T ∣ amplitudePoly T D L (line r p)-C c

theorem PointSystem.shift (h : PointSystem s x m a b c u) (q : F) :
    PointSystem s (fun i => x i+q) m (a-b*q) b c u := by
  refine ⟨fun i hi j hj e => h.distinct hi hj (add_right_cancel e),?_,h.source,
    ⟨h.powers.ne,?_⟩⟩
  · intro i hi
    simpa only [gap,add_sub_add_right_eq_sub,eval_C] using h.signed i hi
  intro i hi hm
  rw [show a-b*q+b*(x i+q) = a+b*x i by ring]
  simpa only [phase,weightProduct,add_sub_add_right_eq_sub] using h.powers.eqn i hi hm

theorem PointSystem.monic_line (h : PointSystem s x m a b c u) (hn : 0 < num s m 3)
    (hm : ∀ i ∈ s, m i ≤ 3) :
    ∃ r c' : F, ∃ p : Bool, (p = false ↔ b = 0) ∧ c' ≠ 0 ∧
      let f := part s x m
      f 3 ∣ amplitudePoly (f 3) (f 2) (f 1) (line r p) - C c' := by
  have hi (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hne : i ≠ j) : IsUnit (x i-x j) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => hne (h.distinct hi hj e)))
  by_cases hb : b = 0
  · obtain ⟨i,hit⟩ := Finset.card_pos.mp hn
    obtain ⟨hit,hi'⟩ := mem_fibre.mp hit
    have ha : a ≠ 0 := by
      intro e
      have hv := h.powers.eqn i hit hi'
      simp [e,hb,h.powers.ne.symm] at hv
    have h₀ : Powers s x m 1 0 (c/a^7) := by
      refine ⟨div_ne_zero h.powers.ne (pow_ne_zero _ ha),fun j hj hm => ?_⟩
      have hv := h.powers.eqn j hj hm
      rw [eq_div_iff (pow_ne_zero _ ha),mul_comm _ (a^7)]
      simpa [hb] using hv
    exact ⟨0,_,false,by simp [hb],h₀.ne,by simpa [line] using h₀.amplitude hm hi⟩
  have h₀ : Powers s x m (a/b) 1 (c/b^7) := by
    refine ⟨div_ne_zero h.powers.ne (pow_ne_zero _ hb),fun j hj hm => ?_⟩
    rw [eq_div_iff (pow_ne_zero _ hb),mul_right_comm,← mul_pow,
      show (a/b+1*x j)*b = a+b*x j by rw [add_mul,div_mul_cancel₀ _ hb,one_mul,mul_comm (x j)]]
    exact h.powers.eqn j hj hm
  exact ⟨-(a/b),_,true,by simp [hb],h₀.ne,
    by simpa [line,sub_eq_add_neg,add_comm] using h₀.amplitude hm hi⟩

theorem PointSystem.system (h : PointSystem s x m a b c u) (hs : Shape s m n d l g)
    (hn : 0 < n) (hc : (n:F) ≠ 0) :
    ∃ (q r w : F) (p : Bool), (p = false ↔ b = 0) ∧
      let f := part s (fun i => x i+q) m
      System n d l g p (f 3) (f 2) (f 1) (f 0) r u w := by
  let q := -(∑ i ∈ fibre s m 3, x i)/n
  let y := fun i => x i+q
  have ht := hs.triples
  have hp : 0 < (fibre s m 3).card := by rw [← ht] at hn; exact hn
  have hh := h.shift q
  obtain ⟨r,w,p,hp',hw,hv⟩ := hh.monic_line hp hs.upper
  refine ⟨q,r,w,p,hp',part_monic ..,part_monic ..,part_monic ..,part_monic ..,
    (part_degree ..).trans ht,(part_degree ..).trans hs.doubles,
    (part_degree ..).trans hs.singles,(part_degree ..).trans hs.extra,?_,h.source,hw,?_,hv⟩
  · change (sites (fibre s m 3) y).coeff (n-1) = 0
    unfold num at ht
    rw [sites,← ht,prod_X_sub_C_coeff_card_pred _ y hp]
    unfold y
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,ht]
    unfold q
    rw [mul_div_cancel₀ _ hc,add_neg_cancel,neg_zero]
  rw [← (factored y hs.upper).2]
  exact hh.signed.numerator_eq hh.distinct (hp.trans_le (Finset.card_le_card (fibre_sub _ _ _)))

end J2.TwoFiftyFive.Triple
