module

public import J2.NestedSevens.Split
public import J2.SixPair.Positive

/-! # The seven critical groups give an upper bound of 1043 at the positive end -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow Pivot

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}
variable [CharZero K] [IsAlgClosed K] {L : Type*} [Field L] [IsAlgClosed L]

theorem Inner.bound (h : Inner U V) (t : Point K L)
    (hd : (border U).natDegree = 14) (he : localJac 14 21 U V = MvPolynomial.C J*x K^29)
    (hj : J ≠ 0) : t.AtMost 230 (t.total 1 U V) := by
  obtain ⟨a,b,hn,h₁,h₂,hc⟩ := h.sites
  have ht : Tie (center a U) (center a V) 2 3 6 1 1 := by
    obtain ⟨_,_,path,_,p⟩ := hc.forced SixPair.no_children (by decide : Nat.Coprime 1 1) rfl
    cases path with
    | refl => exact p
    | push _ u _ s h =>
      have := s.after u h p
      have := u.ap
      omega
  have hu := move_source (a := 1) (b := 1) (m := 12) (n := 18)
    ht.first ht.second he (E' := 2) (D' := 3) (j := 0) rfl rfl rfl
  have hs := t.separate_local (by decide : 0 < 1) hu (by simpa using hj)
  have hh := t.terminal (i := 1) (a := 1) (b := 1) (m := 12) (n := 18) (j := 17)
    (by decide) (by decide) (by decide) ht.first ht.second h₁ (by decide) rfl rfl hs
  have hl := t.light h₂ (by decide) (E := 14) (F := 21) (c := 6) (a := 7) (j := 14)
    rfl rfl rfl he hj (by decide +kernel)
  exact t.pair (by decide : 0 < 1) hd (by decide) (t.separate_local (by decide) he hj)
    hn h₁ h₂ (by decide) (by decide) hh hl

namespace Ready

variable (h : Ready P Q f J z v) (t : Point K L)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem order (hw : f.rootMultiplicity w = 7) : (border P).rootMultiplicity w = 14 := by
  rw [h.first,order_pow h.monic.ne_zero,hw]

theorem single (hw : f.rootMultiplicity w = 7) : t.AtMost 490 (t.single 1 P Q w) := by
  obtain ⟨u,hh⟩ := h.split hw
  have ho := h.order hw
  have he := move_source (a := 1) (b := 1) (m := 14) (n := 21)
    u.first u.second h.equation (E' := 14) (D' := 21) (j := 29) rfl rfl rfl
  have hd := move_degree (m := 14) (a := 1) (b := 1)
    u.first (by decide) (by decide) ho (by decide) rfl
  exact t.transfer (i := 1) (a := 1) (b := 1) (m := 14) (n := 21) (j := 20)
    (by decide) (by decide) (by decide) u.first u.second ho (by decide) rfl rfl
    (hh.bound t hd he (by simpa using h.jn))

set_option maxRecDepth 4096 in
theorem positive (hu : MonicY P 28) : t.AtMost 1043 (t.cross (t.e^1) P Q) := by
  have hd : (border P).natDegree = 28 := hu.border_degree
  rw [← t.total_cross (by decide : 0 < 1) (base_nz hd (by decide))
    ((t.top (m := 27) hu _).1.trans (base_degree hd).symm)]
  exact t.pair (by decide : 0 < 1) hd (by decide) (t.separate_local (by decide) h.equation h.jn)
    h.nz.symm (h.order h.first_site) (h.order h.second_site) (by decide) (by decide)
    (h.single t h.first_site) (h.single t h.second_site)

end Ready

end J2.NestedSevens
