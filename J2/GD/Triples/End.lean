module

public import J2.GD.Triples.Pair
public import J2.GD.Triples.Finite
public import J2.Poles.Gather

/-! # Noncancellation for the entire 12-column face, without a global degree assumption -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

open Poles Residue

variable {K : Type*} [Field K] [CharZero K] {P Q B R : Plane K}
  {A H L f : Polynomial K} {x y z J c v w u : K} {xs : List K} {γ : ℕ}

theorem three (hh : H.Monic) (hl : L.Monic) (dh : H.natDegree = 3) (dl : L.natDegree = 3)
    (hc : c ≠ 0) (hj : J ≠ 0) (hr : Relation A H L c)
    (he : A = (X-C x)*((X-C y)*(X-C z)))
    (hv : Law J A L x v) (hw : Law J A L y w) (hu : Law J A L z u)
    (hs : v+w+u = 0) : False := by
  have hcore : A = core [x,y,z] := by simp [he,core]
  obtain ⟨a,b,k,d,t,s,ht,hb,hA,hL⟩ := normalize hr hc (hcore ▸ monic [x,y,z]) hh hl
    (by rw [hcore,degree]; rfl) dh dl
  rw [he] at hA
  obtain ⟨p,q,r,hp,hq,hr',hB⟩ := transform_factors ht hA
  rw [← he] at hA
  exact no_cancel (cancel hb (div_ne_zero hj (pow_ne_zero 2 ht)) hB
    (Law.change ht hA hL hp hv) (Law.change ht hA hL hq hw) (Law.change ht hA hL hr' hu) hs)

theorem sum_ne (hh : H.Monic) (hl : L.Monic) (dh : H.natDegree + 3*xs.length = 12)
    (dl : L.natDegree + 3 = 2*xs.length) (hc : c ≠ 0) (hj : J ≠ 0)
    (hr : Relation (core xs) H L c) (hsize : xs.length = 2 ∨ xs.length = 3)
    {w : K → K} (hw : ∀ z ∈ xs, Law J (core xs) L z (w z)) : (xs.map w).sum ≠ 0 := by
  intro hs
  rcases xs with _|⟨x,_|⟨y,_|⟨z,_|⟨u,us⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hsize dh dl
  · omega
  · omega
  · simp only [core,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.sum_cons,List.sum_nil,add_zero] at hr hw hs
    exact pair hh hl (by omega) (by omega) hc hj hr (hw x (by simp)) (hw y (by simp)) hs
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc] at hs
    exact three hh hl (by omega) (by omega) hc hj hr (x := x) (y := y) (z := z)
      (by simp [core]) (hw x (by simp)) (hw y (by simp)) (hw z (by simp)) hs
  · omega

omit [CharZero K] in
theorem root {z : K} (hz : z ∈ xs) : (core xs).IsRoot z := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [show core (a::xs) = (X-C a)*core xs from rfl,IsRoot,eval_mul]
    rcases List.mem_cons.mp hz with rfl|hz
    · simp
    · exact mul_eq_zero_of_right _ (ih hz)

theorem noncancel [IsAlgClosed K] (h : Face 3 4 4 3 12 P Q f J)
    (hp : Piece P Q B R (3*12) 40) (hb : border B = border P)
    (hz : f.IsRoot 0) (hn : (0::xs).Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 3) (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1)
    (hl : xs.length = 2 ∨ xs.length = 3) : entry R 5 35 ≠ 0 := by
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨H,L,c,hm,hL,dh,dl,he,hc,hr⟩ :=
    reduce hS h.monic h.degree (List.nodup_cons.mp hn).2 hx hy
  have light (a : K) (ha : 0 < f.rootMultiplicity a) (ht : a ∉ xs) :
      Silent P Q 3 (f.rootMultiplicity a) 40 5 a := by
    rw [show f.rootMultiplicity a = 1 by have := hy _ ht; omega]
    rintro v ⟨U,V,hw,hu,hv⟩
    by_contra hv'
    have hh := hw.weight (by decide) hu (by decide) (hv.trans_ne hv') (h.source.centered a) (by decide)
    norm_num at hh
  obtain ⟨w,hw,hv⟩ := hp.gather (hb.trans h.first) h.monic h.degree hz (by decide)
    (by decide : 5 < 40) hn (by intro a ha; rw [hx a ha]; decide) light
  have hj := div_ne_zero (mul_ne_zero (show (25:K) ≠ 0 by norm_num) h.jn) (pow_ne_zero 2 hc)
  refine hw ▸ sum_ne hm hL dh dl hc hj hr hl (w := w) ?_
  intro a ha
  apply at_triple h he hr hc (root ha) (hx a ha)
  simpa only [hx a ha] using hv a ha

end J2.GD.Triples
