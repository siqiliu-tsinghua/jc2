module

public import J2.NestedSevens.Lower
public import J2.NestedSevens.Positive
public import J2.SixPair.Whole
public import J2.Poles.Reverse

/-! # The degree-26 reverse remainder bounds the other end by 63 against a required 64 -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow Pivot

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}
variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 550000 in
theorem Ready.short (h : Ready P Q f J z v)
    (hp : Bound (dir 1 1) P 28) (hq : Bound (dir 1 1) Q 42) :
    Cusp.Short (border (retreat 1 1 28 P)) (border (retreat 1 1 42 Q)) 14 := by
  have hd : (border P).natDegree = 28 := by rw [h.first,natDegree_pow,h.degree]
  have he : (border Q).natDegree = 42 := by rw [h.second,natDegree_pow,h.degree]
  have hx : Bound (dir 1 1) (x K^56) 56 := (bound_x K _).pow 56
  have ht : Bound (dir 1 1) (tail v P Q) 84 :=
    ((hq.pow 2).sub (hp.pow 3)).sub ((hx.mul hp).C_mul v)
  let W := reindex (dir 1 1) 84 1 (tail v P Q)
  have hn : (border W).natDegree = 26 := by
    obtain ⟨G,hG⟩ := h.start
    have hm : G.natDegree = 26 := by
      have hh' := (law (r := 2) (D := 14) (H := 84) (n := 63) (t := 3)
        (by decide) (by decide) one_ne_zero h.monic.ne_zero
        (z := 0) (by rw [h.first_site]; decide) (by rw [h.first_site,h.degree]; decide)
        (by rw [map_one,one_mul,h.first])
        (show First (localJac (↑(2:ℕ)*↑(14:ℕ)) ↑(84:ℕ) P (tail v P Q)) 63 (C (2*J)*f^3) from
          ⟨mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (by norm_num) h.jn))
            (pow_ne_zero _ h.monic.ne_zero),_,h.source,by rw [map_mul,border_C,h.second]⟩)
        (by decide) hG).degree
      rw [h.degree] at hh'
      omega
    have hu : Bound (inward 0 1) (tail v P Q) (-58) := (hG.layer 84).top.bound
    have hh := ht.reverse_slope hu
    norm_num at hh
    refine SixPair.end_degree (m := 26) hh ?_
    change entry (reindex (dir 1 1) 84 1 (tail v P Q)) 0 26 ≠ 0
    rw [ht.reindex_entry (i := 58) (by decide),hG.entry,← hm,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hG.ne
  refine ⟨by decide,SixPair.reversed_degree (n := 1) hp (by decide) hd (by decide),
    SixPair.reversed_degree (n := 1) hq (by decide) he (by decide),v,border W,?_,
    by omega,by omega⟩
  have h₁ : reindex (dir 1 1) 84 1 (Q^2) = retreat 1 1 42 Q^2 := hq.reindex_pow 1 2
  have h₂ : reindex (dir 1 1) 84 1 (P^3) = retreat 1 1 28 P^3 := hp.reindex_pow 1 3
  have h₃ : reindex (dir 1 1) 84 1 (x K^56*P) = retreat 1 1 28 P := by
    have ha := hx.reindex_mul hp 1
    rw [SevenOrbit.index_x (n := 0) (by decide),pow_zero,one_mul] at ha
    exact ha
  have hw : W = retreat 1 1 42 Q^2-retreat 1 1 28 P^3-MvPolynomial.C v*retreat 1 1 28 P := by
    unfold W tail
    rw [map_sub,map_sub,reindex_C_mul,h₁,h₂,h₃]
  rw [hw,map_sub,map_sub,map_mul,border_C,map_pow,map_pow]
  ring

set_option maxRecDepth 4096 in
theorem Ready.impossible (h : Ready P Q f J z v)
    (hp : Level (dir 1 1) P 28) (hq : Level (dir 1 1) Q 42) : False := by
  have hu := h.unit hp
  have hr : MonicY (retreat 1 1 28 P) 28 := hu.dir_invert (b := 1) hp (by decide)
  obtain ⟨L,_,_,⟨t⟩⟩ := Pivot.over K
  have hd : (t.line 1 (retreat 1 1 28 P)).natDegree = 27 := (t.top (m := 27) hr _).1
  have hw := reverse_cross (a := 1) (b := 1) (m := 28) (n := 42) (i := 27) (j := 41)
    t hp hq rfl rfl hd
  have hb := Cusp.terminal t (h.short hp hq) (d := 5) (by decide)
    (reverse_source hp hq h.equation (by decide)) h.jn
  rw [t.total_cross (by decide : 0 < 1) (base_nz hr.border_degree (by decide))
    (hd.trans (base_degree hr.border_degree).symm),pow_one] at hb
  have hh := SevenOrbit.compare (i := 1) (j := 1) (m := 27) (c := 41*27)
    t hu h.equation h.jn (by decide) (by decide) (h.positive t hu) hb hw
  exact (by decide : ¬ 41*27*1 ≤ 1043*1+(5*(14-1)-2)*1) hh

theorem exclude (g : Routed P Q H z 2 3 98 14 42 7 7 1 7 6 6
    ⟨98,14,[(⟨98,14,8,1,14⟩,[7])]⟩) : False := by
  obtain ⟨_,_,_,_,_,h,hp,hi⟩ := input g
  obtain ⟨_,_,_,hr,hu⟩ := h.prepare hp hi
  obtain ⟨_,_,t,h₁,h₂⟩ := hr.lower (k := 9) (by decide) hu
  exact t.impossible h₁ h₂

end J2.NestedSevens
