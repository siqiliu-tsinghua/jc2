module

public import J2.Poles.Forced

/-! # The seventh coefficient of the residue of P²/Q -/

@[expose] public section
noncomputable section
namespace J2

open Residue MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {E F : ℕ} {c : ℤ}

theorem Residue.Source.swap (h : Source P Q E F c) : Source Q P F E c := by
  obtain ⟨J,hj⟩ := h
  refine ⟨-J,?_⟩
  rw [add_comm (F:ℤ),map_neg,neg_mul,← hj]
  unfold localJac
  ring

namespace OneThirtyTwo
open Poles

variable [CharZero K] [IsAlgClosed K] {f : Polynomial K} {J z : K}

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 4 3 2 9 4 P Q R f J

omit [CharZero K] [IsAlgClosed K] in
theorem exchange (h : Input P Q R f J) :
    ∃ S, Table Q (P^2) S 36 54 4 := by
  have hm : MonicY Q 36 := by
    refine ⟨h.table.second.axis_of_level (by decide),?_⟩
    have hd : (f^4).natDegree = 36 := by rw [Polynomial.natDegree_pow,h.degree]
    change slice Q (4*9) = _
    rw [h.table.second.slice_corner,h.second,show 4*9 = (f^4).natDegree from hd.symm,
      Polynomial.coeff_natDegree,(h.monic.pow 4).leadingCoeff,map_one]
  exact table hm (by decide) (by decide) h.table.second (h.table.first.pow 2)

theorem seventh (h : Input P Q R f J) {S : Plane K} (hs : Table Q (P^2) S 36 54 4) :
    entry S 7 35 = 0 := by
  have hj := (h.table.source (E' := 99) (F' := 132) h.source (by decide) (by decide)
    (by decide)).swap.power 2
  have he : invert 4 54 (P^2) = (invert 4 (3*9) P)^2 := by
    rw [pow_two,pow_two,invert,invert,← h.table.first.reindex_mul h.table.first]
    rfl
  have hr := hs.reverse 340
  rw [he] at hr
  by_contra hn
  have ht := hs.reverse_entry (i := 7) (u := 69) (j := 35) (by decide)
  exact absurd (hr.power_global (by decide) (by decide : 69+2*132 < 340)
    (ht.trans_ne hn) hj (by decide)) (by decide)

theorem focus (h : Input P Q R f J) (hz : f.rootMultiplicity z = 6) :
    Vanishes (center z Q) ((center z P)^2) 24 80 7 := by
  obtain ⟨S,hs⟩ := exchange h
  have hv := seventh h hs
  obtain ⟨_,_,V,v,_,_,_,_,hw,_,ht,he⟩ :=
    (hs.forward 80).at_root (r := 4) (m := 9) h.second h.monic h.degree hz
      (by decide) (by decide) (by decide) (by decide : 7 < 80)
  have hn : entry V 7 (4*(9-6)-1) = 0 := by
    by_contra hh
    obtain ⟨w,k,U,W,hk,hl,_,hf,hw',hb,hr⟩ := hw.local_pole (by decide) (by decide : 7 < 80) hh
    rw [h.second,order_pow h.monic.ne_zero] at hf
    have hm : f.rootMultiplicity w ≤ 1 := by
      by_contra! hn
      have ht := (h.chart (z := w) rfl (by omega)).survives (by omega : f.rootMultiplicity w ≤ 3)
      rcases show f.rootMultiplicity w = 2 ∨ f.rootMultiplicity w = 3 by omega with hu|hu <;>
        rw [hu] at ht <;> exact absurd ht (by decide +kernel)
    have ht' := hw'.power_weight hk hb (by decide : 7+2*12 < 80) hr
      ((h.source.swap.power 2).centered w) (by omega)
    omega
  rw [hv,hn,add_zero] at he
  rw [← he,map_pow] at ht
  exact ht

end OneThirtyTwo
end J2
