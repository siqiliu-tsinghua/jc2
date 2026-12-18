module

public import J2.Twenty345.Quotient
public import J2.Twenty345.Limits

/-! # Lifting a constant branch at five coincident triple sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} {r : A} [CharP (ResidueField A) 5]

omit [CharP (ResidueField A) 5] in
theorem part_unit (ht : t = fibre s (red x) z) (hi : i ∈ t) {k : ℕ}
    (hk : num t m k = 0) : IsUnit ((part s x m k).eval (x i)) := by
  rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,part_map,part,sites,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro he
  have hh : j ∈ t := by
    rw [ht] at hi ⊢
    exact mem_fibre.mpr ⟨(mem_fibre.mp hj).1,he.symm.trans (mem_fibre.mp hi).2⟩
  have h : j ∈ fibre t m k := mem_fibre.mpr ⟨hh,(mem_fibre.mp hj).2⟩
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨j,h⟩)) hk

theorem unscale {P Q : Polynomial A} {c : A}
    (ht : t = fibre s (red x) z) (hi : Set.InjOn x s)
    (hc : B.natDegree < t.card) (hb : B.map (residue A) ≠ 0)
    (f : Zoom t x y a d) (l : Lifted B E a d r) (hE : ConstantUnit E)
    (hp : ∀ i ∈ t, IsUnit (P.eval (x i))) (hq : ∀ i ∈ t, IsUnit (Q.eval (x i)))
    (hu : u ≠ 0) (he : ∀ i ∈ t, u*(B.eval (x i)^7*P.eval (x i)) = c*Q.eval (x i)) :
    IsUnit r ∧ ∃ k : A, IsUnit k ∧ sites t x ∣ B^7*P-C k*Q := by
  have hd : Set.InjOn x t := hi.mono (ht.symm ▸ fibre_sub _ _ _)
  have ht' : t.Nonempty := Finset.card_pos.mp (by omega)
  have hw (i : ι) (hi : i ∈ t) :
      u*r^7*(E.eval (y i)^7*P.eval (x i)) = c*Q.eval (x i) := by
    rw [← he i hi,l.value f hi,mul_pow]
    ring
  obtain ⟨k,hk,hk'⟩ := proportional_values ht' (mul_ne_zero hu (pow_ne_zero _ l.ne))
    hp hq (fun i _ => hE.unit (y i)) hw
  obtain ⟨b,hb',hg⟩ := hE
  have h₇ : ((7:ℕ) : ResidueField A) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff _ 5]; decide
  obtain ⟨U,hU⟩ := integral_interpolation hd (fun i hi => f.center hi)
    (v := fun i => E.eval (y i)) (a := b) (Q := C k*Q) (fun i _ => by
      rw [← eval_map_apply,hg,eval_C]) hb' h₇ hp (fun i hi => by
      rw [hk' i hi,eval_mul,eval_C])
  have hr : IsUnit r := by
    rw [← residue_ne_zero_iff_isUnit]
    intro hz
    have hh : sites t x ∣ B-C r*U := by
      apply sites_of_vanish hd
      intro i hi
      rw [eval_sub,eval_mul,eval_C,hU i hi,l.value f hi,sub_self]
    have hv := Polynomial.map_dvd (residue A) hh
    rw [sites_map,Polynomial.map_sub,Polynomial.map_mul,map_C,hz,map_zero,zero_mul,sub_zero] at hv
    have hh := (natDegree_le_of_dvd hv hb).trans natDegree_map_le
    rw [sites_degree] at hh
    omega
  refine ⟨hr,r^7*k,(hr.pow _).mul hk,sites_of_vanish hd (fun i hi => ?_)⟩
  rw [eval_sub,eval_mul,eval_pow,eval_mul,eval_C,l.value f hi,mul_pow,mul_assoc,hk' i hi,
    ← mul_assoc,sub_self]

theorem Shape.all_five (h : Shape t m 5 0 0 0) : t.card = 5 ∧ ∀ i ∈ t, m i = 3 := by
  have hc := (counts h.upper).1
  rw [h.extra,h.singles,h.doubles,h.triples] at hc
  have he := Finset.eq_of_subset_of_card_le (fibre_sub t m 3)
    (show t.card ≤ num t m 3 by rw [h.triples,hc])
  exact ⟨hc,fun i hi => (mem_fibre.mp (he.symm ▸ hi : i ∈ fibre t m 3)).2⟩

theorem Patch.five_lift (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 2)
    (ht : t = fibre s (red x) z) (hs : Shape t m 5 0 0 0)
    (hu : u ∣ 5) :
    (∀ j ∈ t, IsUnit (B.eval (x j))) ∧
    ∃ H : Polynomial A, ∃ k : A, ConstantUnit H ∧ IsUnit k ∧
      sites t x ∣ B^7*((part s x m 2)^4*part s x m 1*H)-C k*(part s x m 0)^2 := by
  obtain ⟨hc,hm⟩ := Shape.all_five hs
  obtain ⟨y,a,d,v,g,hv,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,f,hl⟩ := l.down ht g (by rw [hs.triples]; decide)
  have he := p.five_separate hl hs (p.small_unit (by omega)
    (five_scale hu hv (by omega) g.small h.ne)) ((f.degree g.ne).le.trans hb)
  obtain ⟨H,c,hH,_,hh⟩ := h.quotient l
  let q := part s x m
  have hp (j) (hj : j ∈ t) : IsUnit (((q 2)^4*q 1*H).eval (x j)) := by
    rw [eval_mul,eval_mul,eval_pow]
    exact (((part_unit ht hj hs.doubles).pow _).mul (part_unit ht hj hs.singles)).mul (hH.unit _)
  have hq (j) (hj : j ∈ t) : IsUnit (((q 0)^2).eval (x j)) := by
    rw [eval_pow]
    exact (part_unit ht hj hs.extra).pow _
  obtain ⟨hr,k,hk,hd⟩ := unscale (c := c) ht h.distinct (by omega : B.natDegree < t.card)
    l.primitive g f he hp hq (pow_ne_zero 2 h.ne)
    (fun j hj => hh j ((ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) hj) (hm j hj))
  refine ⟨fun j hj => ?_,H,k,hH,hk,hd⟩
  rw [f.value g hj]
  exact hr.mul (he.unit _)

end J2.Twenty345
