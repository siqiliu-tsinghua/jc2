module

public import J2.Twenty345.Transport

/-! # The exact system when the scaled sites are pairwise distinct -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} {F : Type*} [Field F] {w : ι → F} {E : F[X]} {b r : F}

structure Separated (s : Finset ι) (w : ι → F) (m : ι → ℕ) (E : F[X]) (b r : F) : Prop where
  distinct : Set.InjOn w s
  signed : Signed s w (sign m) b (C 1)
  source : b ≠ 0
  poly : E ≠ 0
  constant : r ≠ 0
  eqn : ∀ i ∈ s, m i = 3 → E.eval (w i)^7 * phase s w m i = r

theorem Patch.separated (h : Patch s x m u) (hl : Law s x m B) (hu : IsUnit u)
    (hd : B.natDegree < num s m 3) :
    ∃ b r, Separated s (red x) m (B.map (residue A)) b r := by
  obtain ⟨hi,b,hb,hv⟩ := h.unit_clock hu
  obtain ⟨H,c,⟨e,he,he'⟩,_,hh⟩ := hl.values
  have ha (j : ι) (hj : j ∈ s) (hm : m j = 3) :
      (B.map (residue A)).eval (red x j)^7 * phase s (red x) m j = residue A c/e := by
    apply (eq_div_iff he).mpr
    rw [← hh j hj hm,map_mul,map_mul,map_pow,← eval_map_apply,← eval_map_apply,
      he',eval_C,phase,product_map]
    rfl
  refine ⟨b,_,hi,hv,hb,hl.primitive,?_,ha⟩
  intro hz
  have hv : part s (red x) m 3 ∣ B.map (residue A) := by
    apply sites_dvd (fun i hi' j hj hn => isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun e => hn (hi (mem_fibre.mp hi').1 (mem_fibre.mp hj).1 e))))
    intro i hi'
    obtain ⟨hi',hm⟩ := mem_fibre.mp hi'
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((ha i hi' hm).trans hz)).resolve_right
      (phase_ne hi hi'))
  have he := natDegree_le_of_dvd hv hl.primitive
  rw [part_degree] at he
  exact (not_lt_of_ge (he.trans natDegree_map_le)) hd

theorem Separated.shift (h : Separated s w m E b r) (q : F) :
    Separated s (fun i => w i+q) m (E.comp (X-C q)) b r := by
  refine ⟨fun i hi j hj e => h.distinct hi hj (add_right_cancel e),?_,h.source,?_,h.constant,?_⟩
  · intro i hi
    simpa only [gap,add_sub_add_right_eq_sub,eval_C] using h.signed i hi
  · intro he
    have hh := congrArg (fun P : F[X] => P.comp (X+C q)) he
    simp only [comp_assoc,sub_comp,X_comp,C_comp,add_sub_cancel_right,comp_X,zero_comp] at hh
    exact h.poly hh
  intro i hi hm
  simpa only [eval_comp,eval_sub,eval_X,eval_C,add_sub_cancel_right,phase,weightProduct,
    add_sub_add_right_eq_sub] using h.eqn i hi hm

structure Tile (n d l k : ℕ) (T D L E : F[X]) (b : F) : Prop where
  mt : T.Monic
  md : D.Monic
  ml : L.Monic
  me : E.Monic
  dt : T.natDegree = n
  dd : D.natDegree = d
  dl : L.natDegree = l
  de : E.natDegree = k
  center : n ≠ 5 → T.coeff (n-1) = 0
  source : b ≠ 0
  clock : bracket T D L 1 = C b
  phase : ∃ c : F, T ∣ E^7*D^4*L-C c

variable {n j l : ℕ}

theorem Separated.clock (h : Separated s w m E b r) (hs : Shape s m n j l 0)
    (hn : 0 < n) :
    let f := part s w m
    bracket (f 3) (f 2) (f 1) 1 = C b := by
  have hp : 0 < (fibre s m 3).card := by change 0 < num s m 3; rwa [hs.triples]
  have hh := h.signed.numerator_eq h.distinct (hp.trans_le (Finset.card_le_card (fibre_sub _ _ _)))
  have hg : part s w m 0 = 1 := by rw [part,Finset.card_eq_zero.mp hs.extra,sites,Finset.prod_empty]
  rwa [(factored w hs.upper).2,hg] at hh

theorem Separated.dvd (h : Separated s w m E b r) (hs : Shape s m n j l 0)
    (hn : 0 < n) :
    let f := part s w m
    ∃ c : F, f 3 ∣ GD.unitLeading E^7*f 2^4*f 1-C c := by
  let f := part s w m
  refine ⟨49*r*E.leadingCoeff⁻¹^7/b^2,?_⟩
  apply sites_dvd (fun i hi j hj hn => isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e => hn (h.distinct (mem_fibre.mp hi).1 (mem_fibre.mp hj).1 e))))
  intro i hi
  have hz : (f 3).eval (w i) = 0 := sites_eval w hi
  have hv := congrArg (eval (w i)) (h.clock hs hn)
  change (bracket (f 3) (f 2) (f 1) 1).eval (w i) = _ at hv
  simp only [bracket,eval_add,eval_sub,eval_mul,eval_ofNat,eval_C,hz,mul_zero,zero_mul,
    add_zero,sub_zero,mul_one] at hv
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have hp := h.eqn i hi hm
  rw [phase_triple hs.upper w hi hm] at hp
  change (GD.unitLeading E^7*f 2^4*f 1-C _).eval (w i) = 0
  simp only [GD.unitLeading,eval_sub,eval_mul,eval_C,eval_pow]
  rw [sub_eq_zero,eq_div_iff (pow_ne_zero _ h.source),← hv,← hp]
  unfold f
  ring

theorem Separated.tile [CharP F 5] (h : Separated s w m E b r) (hs : Shape s m n j l 0)
    (hn : 0 < n) (h₇ : n < 8) :
    ∃ T D L U : F[X], Tile n j l E.natDegree T D L U b := by
  let q := -(∑ i ∈ fibre s m 3, w i)/n
  let y := fun i => w i+q
  have hp : 0 < (fibre s m 3).card := by change 0 < num s m 3; rwa [hs.triples]
  have h' := h.shift q
  refine ⟨_,_,_,_,part_monic ..,part_monic ..,part_monic ..,GD.unit_monic h'.poly,
    (part_degree ..).trans hs.triples,(part_degree ..).trans hs.doubles,
    (part_degree ..).trans hs.singles,?_,?_,h.source,h'.clock hs hn,h'.dvd hs hn⟩
  · rw [GD.unit_degree h'.poly,natDegree_comp,natDegree_X_sub_C,mul_one]
  intro he
  have hc : (n:F) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff F 5]; omega
  have ht := hs.triples
  unfold num at ht
  change (sites (fibre s m 3) y).coeff (n-1) = 0
  rw [sites,← ht,prod_X_sub_C_coeff_card_pred _ y hp]
  unfold y
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,ht]
  unfold q
  rw [mul_div_cancel₀ _ hc,add_neg_cancel,neg_zero]

end J2.Twenty345
