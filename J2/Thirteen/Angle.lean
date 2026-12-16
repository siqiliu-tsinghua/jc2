module

public import J2.Thirteen.Stationary
public import J2.Poles.SingleMoment
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # The order-nine moment at the 3/5 corner -/

@[expose] public section
noncomputable section
namespace J2.Thirteen
open Polynomial GD Residue

variable {K : Type*} [Field K] {P Q H G R B V : Plane K} {m N i : ℕ} {v z J : K}
variable {A D U W S T : K[X]} {p q L : K}

open Poles

abbrev side (m : ℕ) (P : Plane K) := reindex (inward 3 5) (-((3:ℤ)*m)) 1 P

theorem read_row (h : Bound (inward 3 5) P (-((3:ℤ)*m))) (i j : ℕ) :
    (coeffX (side m P) i).coeff j =
      if 3*j ≤ i+3*m then
        if 5 ∣ i+3*m-3*j then (slice P j).coeff ((i+3*m-3*j)/5) else 0 else 0 := by
  have hz : zoom 3 5 P = x K^(3*m)*side m P := zoom_eq (m := 3*m) (by push_cast; exact h)
  rw [coeffX_coeff,← entry_pad (side m P) i j (3*m),← hz,← slice_coeff,slice_zoom,
    coeff_X_pow_mul',coeff_expand (by decide)]

theorem degree (h : Bound (inward 3 5) P (-((3:ℤ)*m))) (i : ℕ) :
    (coeffX (side m P) i).natDegree ≤ m+i/3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [read_row h,ite_eq_right (by omega)]

variable [CharZero K] [IsAlgClosed K]

theorem residue (h : Data 2 5 8 2 16 4 P Q R A J) (hz : A.rootMultiplicity z = 13) :
    Value ((center z P)^2) (center z Q) 52 256 9 0 := by
  obtain ⟨S,hS⟩ := table (h.table.monic.pow 2) (by decide) (by decide : 0 < 4)
    (level_pow h.table.first 2) h.table.second
  have hv : entry S 9 (2*(2*16)-1) = 0 := by
    have hh := (h.table.source h.source (by decide) (E' := 112) (F' := 280) rfl rfl).single.denominator
      (by decide : 0 < 2)
    have h₀ : invert 4 (2*(2*16)) (P^2) = (invert 4 (2*16) P)^2 :=
      h.table.first.reindex_pow 1 2
    rw [← h₀] at hh
    by_contra hn
    have := (hS.reverse 600).rational_global (by decide) (i := 59) (by decide)
      ((hS.reverse_entry rfl).trans_ne hn) hh (by decide)
    omega
  have ho (b : K) : (border (P^2)).rootMultiplicity b = 2*(2*A.rootMultiplicity b) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  have hh := (hS.forward 256).select_rational (z := z) (k := 52) (by rw [ho,hz])
    (by decide) (by decide) (i := 9) (by decide) (h.source.single.denominator (by decide)) (by
      intro b hb _
      have he := Cover.two_orders h.monic.ne_zero hb
      rw [h.degree,hz] at he
      rw [ho]
      constructor <;> omega)
  rw [map_pow,hv] at hh
  exact hh

omit [IsAlgClosed K] in
theorem next_coefficient (h : border P = (X^3*(X-C z)^13)^2) (hz : z ≠ 0)
    (hp : Bound (inward 3 5) (center z P) (-((3:ℤ)*↑(26:ℕ)))) :
    coeffX (side 26 (center z P)) 3 ≠ 0 := by
  have ht : (coeffX (side 26 (center z P)) 3).coeff 27 = 6*z^5 := by
    rw [read_row hp,ite_eq_left (by decide),ite_eq_left (by decide)]
    change (slice (center z P) 27).coeff 0 = _
    rw [coeff_zero_eq_eval_zero,slice_border,border_center,h,pow_comp,mul_comp,pow_comp,pow_comp,
      X_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm,mul_pow,← pow_mul,← pow_mul]
    change (X^26*(X+C z)^6).coeff (1+26) = _
    rw [coeff_X_pow_mul]
    have he := coeff_derivative ((X+C z)^6) 0
    norm_num [derivative_pow,← coeff_zero_eq_eval_zero] at he
    simpa [coeff_zero_eq_eval_zero,map_ofNat] using he.symm
  intro he
  rw [he,coeff_zero] at ht
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz) ht.symm

theorem exclude_face (h : Face 2 5 8 2 16 P Q A J) (hn : z ≠ 0)
    (hz : A.rootMultiplicity z = 13) (h₀ : A.rootMultiplicity 0 = 3)
    (hr : Value ((center z P)^2) (center z Q) 52 256 9 0) : False := by
  have ch := h.chart hz (by decide)
  obtain ⟨U,V,path,h',T⟩ := ch.forced (a := 3) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  have hf := two_roots h.monic hn h.degree h₀ hz
  have hp : Bound (inward ↑(3:ℕ) ↑(5:ℕ)) (center z P) (-((↑(3:ℕ):ℤ)*↑(26:ℕ))) := T.first
  have hq : Bound (inward ↑(3:ℕ) ↑(5:ℕ)) (center z Q) (-((↑(3:ℕ):ℤ)*↑(65:ℕ))) := T.second
  have g := T.endForm h' path h.first h.second (h.centered z)
    (hf.trans (mul_comm ..)) (d := 1) rfl (by decide) rfl
  have hv := hr.next (by decide) T.ap T.bp (hp.inward_power 2) hq
    (j := 3) rfl (M := 16) (by decide)
  have hj : localJac 2 5 (side 26 (center z P)) (side 65 (center z Q)) =
      x K^0*vertical (C (5*J)) := by
    have he := inward_source hp hq (h.centered z)
    norm_num at he ⊢
    exact he
  have he : side 52 (center z P^2) = (side 26 (center z P))^2 := hp.reindex_pow 1 2
  change AtIndex (side 52 (center z P^2)) (side 65 (center z Q)) 52 16 3 0 at hv
  rw [he] at hv
  apply next_coefficient (z := z) (h.first.trans (by rw [hf])) hn hp
  norm_num at g
  apply stationary (P := side 26 (center z P)) (Q := side 65 (center z Q)) g (by norm_num [h.jn]) hj _ _ _ _ _ hv (by decide)
  · rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
  · have hd : (coeffX (side 26 (center z P)) 1).natDegree ≤ 26 := degree hp 1
    by_contra! hle
    have heq : (coeffX (side 26 (center z P)) 1).natDegree = 26 := by omega
    have ht : (coeffX (side 26 (center z P)) 1).coeff 26 = 0 := by
      rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
    nth_rw 2 [← heq] at ht
    rw [coeff_natDegree,leadingCoeff_eq_zero] at ht
    rw [ht,natDegree_zero] at heq
    contradiction
  · apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
  · exact degree hp 3
  · rw [read_row hq,ite_eq_left (by decide),ite_eq_right (by decide)]

theorem exclude (h : Data 2 5 8 2 16 4 P Q R A J) (hn : z ≠ 0)
    (hz : A.rootMultiplicity z = 13) (h₀ : A.rootMultiplicity 0 = 3) : False :=
  exclude_face h.toFace hn hz h₀ (residue h hz)

end J2.Thirteen
