module

public import J2.Thirteen.Angle

/-! # The twelfth moment at the order-eighteen point over degree 385 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eighteen
open Polynomial GD Residue Poles Thirteen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {z J : K} {A : K[X]}

theorem residue (h : Data 2 5 11 2 22 4 P Q R A J) (hz : A.rootMultiplicity z = 18) :
    Value ((center z P)^2) (center z Q) 72 256 12 0 := by
  obtain ⟨S,hS⟩ := table (h.table.monic.pow 2) (by decide) (by decide : 0 < 4)
    (level_pow h.table.first 2) h.table.second
  have hv : entry S 12 (2*(2*22)-1) = 0 := by
    have hh := (h.table.source h.source (by decide) (E' := 154) (F' := 385) rfl rfl).single.denominator
      (by decide : 0 < 2)
    have h₀ : invert 4 (2*(2*22)) (P^2) = (invert 4 (2*22) P)^2 :=
      h.table.first.reindex_pow 1 2
    rw [← h₀] at hh
    by_contra hn
    have := (hS.reverse 900).rational_global (by decide) (i := 80) (by decide)
      ((hS.reverse_entry rfl).trans_ne hn) hh (by decide)
    omega
  have ho (b : K) : (border (P^2)).rootMultiplicity b = 2*(2*A.rootMultiplicity b) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  have hh := (hS.forward 256).select_rational (z := z) (k := 72) (by rw [ho,hz])
    (by decide) (by decide) (i := 12) (by decide) (h.source.single.denominator (by decide)) (by
      intro b hb _
      have he := Cover.two_orders h.monic.ne_zero hb
      rw [h.degree,hz] at he
      rw [ho]
      constructor <;> omega)
  rw [map_pow,hv] at hh
  exact hh

omit [IsAlgClosed K] in
theorem next_coefficient (h : border P = (X^4*(X-C z)^18)^2) (hz : z ≠ 0)
    (hp : Bound (inward 3 5) (center z P) (-((3:ℤ)*↑(36:ℕ)))) :
    coeffX (side 36 (center z P)) 3 ≠ 0 := by
  have ht : (coeffX (side 36 (center z P)) 3).coeff 37 = 8*z^7 := by
    rw [read_row hp,ite_eq_left (by decide),ite_eq_left (by decide)]
    change (slice (center z P) 37).coeff 0 = _
    rw [coeff_zero_eq_eval_zero,slice_border,border_center,h,pow_comp,mul_comp,pow_comp,pow_comp,
      X_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm,mul_pow,← pow_mul,← pow_mul]
    change (X^36*(X+C z)^8).coeff (1+36) = _
    rw [coeff_X_pow_mul]
    have he := coeff_derivative ((X+C z)^8) 0
    norm_num [derivative_pow,← coeff_zero_eq_eval_zero] at he
    simpa [coeff_zero_eq_eval_zero,map_ofNat] using he.symm
  intro he
  rw [he,coeff_zero] at ht
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz) ht.symm

theorem exclude_face (signal : ∀ {A B f g : K[X]} {u L : K},
    Terminal 2 5 18 5 25 A B f g u L → ¬ NoResidue (A^2) (X*B))
    (h : Face 2 5 11 2 22 P Q A J) (hn : z ≠ 0)
    (hz : A.rootMultiplicity z = 18) (h₀ : A.rootMultiplicity 0 = 4)
    (hr : Value ((center z P)^2) (center z Q) 72 256 12 0) : False := by
  have ch := h.chart hz (by decide)
  obtain ⟨U,V,path,h',T⟩ := ch.forced (a := 3) (b := 5) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  have hf := two_roots h.monic hn h.degree h₀ hz
  have hp : Bound (inward ↑(3:ℕ) ↑(5:ℕ)) (center z P) (-((↑(3:ℕ):ℤ)*↑(36:ℕ))) := T.first
  have hq : Bound (inward ↑(3:ℕ) ↑(5:ℕ)) (center z Q) (-((↑(3:ℕ):ℤ)*↑(90:ℕ))) := T.second
  have g := T.endForm h' path h.first h.second (h.centered z)
    (hf.trans (mul_comm ..)) (d := 1) rfl (by decide) rfl
  have hv := hr.next (by decide) T.ap T.bp (hp.inward_power 2) hq
    (j := 3) rfl (M := 16) (by decide)
  have hj : localJac 2 5 (side 36 (center z P)) (side 90 (center z Q)) =
      x K^0*vertical (C (5*J)) := by
    have he := inward_source hp hq (h.centered z)
    norm_num at he ⊢
    exact he
  have he : side 72 (center z P^2) = (side 36 (center z P))^2 := hp.reindex_pow 1 2
  change AtIndex (side 72 (center z P^2)) (side 90 (center z Q)) 72 16 3 0 at hv
  rw [he] at hv
  apply next_coefficient (z := z) (h.first.trans (by rw [hf])) hn hp
  norm_num at g
  obtain ⟨f,g',ht⟩ := g.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 25) rfl
  apply stationary_of_detected (k := 18) (P := side 36 (center z P)) (Q := side 90 (center z Q))
    (by decide) (g.first 0 (by decide) (by decide)) (signal ht) g (by norm_num [h.jn]) hj _ _ _ _ _ hv (by decide)
  · rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
  · have hd : (coeffX (side 36 (center z P)) 1).natDegree ≤ 36 := degree hp 1
    by_contra! hle
    have heq : (coeffX (side 36 (center z P)) 1).natDegree = 36 := by omega
    have ht : (coeffX (side 36 (center z P)) 1).coeff 36 = 0 := by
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

theorem exclude (signal : ∀ {A B f g : K[X]} {u L : K},
    Terminal 2 5 18 5 25 A B f g u L → ¬ NoResidue (A^2) (X*B))
    (h : Data 2 5 11 2 22 4 P Q R A J) (hn : z ≠ 0)
    (hz : A.rootMultiplicity z = 18) (h₀ : A.rootMultiplicity 0 = 4) : False :=
  exclude_face signal h.toFace hn hz h₀ (residue h hz)

end J2.ThreeEightyNine.Eighteen
