module

public import J2.Conjugate.Probe

/-! # The elevenfold terminal and its four reverse alternatives -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light
open Poles
variable [CharZero K] [IsAlgClosed K]

theorem Data.exclude_pair (h : Data γ P Q R f J) (hv : QuadraticPair P 36 9) : False := by
  obtain ⟨hp,z,hz,_,hd⟩ := hv
  have hl : Bound (dir 2 1) P 36 := by simpa [Level] using hp
  obtain ⟨H,he,hH⟩ := QuadraticChart.express (n := 18) (m := 36) hz hl hd
  obtain ⟨W,hw⟩ := Conjugate.chart hH hl h.tie.first he
  obtain ⟨v,hh⟩ := hw.probe h hH he
  exact (hw.fit h.tie.first).impossible h (pow_ne_zero 2 hz) v hh

theorem Data.exclude (h : Data γ P Q R f J) (hγ : 0 < γ) : False := by
  obtain ⟨U,V,T,hu,hv⟩ := h.cases hγ
  exact hv.elim hu.exclude_regular hu.exclude_pair

theorem exclude {H : Plane K} {z : K}
    (h : Branch P Q H z 45 3 4 33 12 3 1 3 2 11) : False := by
  obtain ⟨_,_,_,_,_,hd⟩ := input h
  exact hd.exclude (by decide)

end J2.Eleven
