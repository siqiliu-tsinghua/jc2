module

public import J2.GD.Double35.Law
public import J2.Residue.CarryPowers
public import J2.OneThirtyTwo.Terminal
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # The swapped third power on the 36/9 column -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R S : Plane K}
    {f g : Polynomial K} {J z v : K}

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 5 9 7 9 11 P Q R f J

theorem local_value (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g)
    (hv : Value (center z Q) (center z (P^3)) 10 240 39 v) :
    Law J (g.eval z) v := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (a := 13) (b := 3)
    (by decide +kernel) (by decide) rfl
  have he := t.endForm h' path h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  have ht : Value (center z Q) (x K^0*(center z P)^3) 10 240 39 v := by
    simpa only [pow_zero,one_mul,map_pow] using hv
  have hw := ht.swapped_power (by decide) path
  rw [pow_zero,one_mul] at hw
  obtain ⟨T,hT,hr,hdiv⟩ := hw.leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 3) rfl (by decide) he.db
  rw [t.first.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
  exact law he h.jn hT hr hdiv

omit [IsAlgClosed K] [CharZero K] in
theorem exchange (h : Input P Q R f J) : ∃ S, Table Q (P^3) S 45 81 11 := by
  have hm : MonicY Q 45 := by
    refine ⟨h.table.second.axis_of_level (by decide),?_⟩
    have hd : (f^5).natDegree = 45 := by rw [Polynomial.natDegree_pow,h.degree]
    change slice Q (5*9) = _
    rw [h.table.second.slice_corner,h.second,show 5*9 = (f^5).natDegree from hd.symm,
      Polynomial.coeff_natDegree,(h.monic.pow 5).leadingCoeff,map_one]
  exact table hm (by decide) (by decide) h.table.second (h.table.first.pow 3)

theorem vanish (h : Input P Q R f J) (hs : Table Q (P^3) S 45 81 11) :
    entry S 39 44 = 0 := by
  have hj := (h.table.source (E' := 270) (F' := 450) h.source (by decide) (by decide)
    (by decide)).swap.power 3
  have he : invert 11 81 (P^3) = (invert 11 (3*9) P)^3 := by
    unfold invert
    exact h.table.first.reindex_pow 1 3
  have hr := hs.reverse 1300
  rw [he] at hr
  by_contra hn
  have ht := hs.reverse_entry (i := 39) (u := 368) (j := 44) (by decide)
  exact absurd (hr.power_global (by decide) (by decide : 368+2*450 < 1300)
    (ht.trans_ne hn) hj (by decide)) (by decide)

theorem silent (h : Input P Q R f J) (z : K) : Silent Q (P^3) 5 1 240 39 z := by
  rintro v ⟨_,_,hr,hb,he⟩
  by_contra hn
  exact absurd (hr.power_weight (by decide) hb (by decide : 39+2*(5*9) < 240)
    (he.trans_ne hn) ((h.source.swap.power 3).centered z) (by decide)) (by decide)

end J2.GD.Double35
