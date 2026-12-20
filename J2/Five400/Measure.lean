module

public import J2.Five400.Read
public import J2.Trace.Residue
public import J2.Residue.Prepare
public import J2.Poles.EqualityCap

/-! # Polynomial linear representatives of weighted residues -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


variable {M : Plane K → K[X]}

omit [CharZero K] [IsAlgClosed K]

theorem unique (hd : (border P).natDegree = m) (hm : 0 < m)
    (h : AtIndex P Q m N i u) (g : AtIndex P Q m N i v) (hi : i < N) : u = v := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,g,rfl⟩ := g
  have hn := ne_zero_of_natDegree_gt (hm.trans_eq hd.symm)
  have hc := leadingCoeff_ne_zero.mpr hn
  have he : border P = C (border P).leadingCoeff*unitLeading (border P) := by
    rw [unitLeading,mul_left_comm,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  have hb := h.border_of_degree (by omega) (unit_monic hn) ((unit_degree hn).trans hd) hc he
  have hg := g.border_of_degree (by omega) (unit_monic hn) ((unit_degree hn).trans hd) hc he
  have ht := x_dvd_entry (h.unique g (hb.trans hg.symm)) hi (m-1)
  rwa [entry_sub,sub_eq_zero] at ht

structure Measure (P Q : Plane K) (m N : ℕ) (M : Plane K → K[X]) : Prop where
  add : ∀ G H, M (G+H) = M G + M H
  scalar : ∀ (A : K[X]) G, M (along A * G) = A * M G
  read : ∀ G i, AtIndex P (G*Q) m N i ((M G).coeff i)

theorem measure_of (D : Trace.Base K) (W : Plane K)
    (h : ∀ G, Piece P (G*Q) D.P (D.rem (G*W)) D.m N) :
    ∃ M, Measure P Q D.m N M := by
  refine ⟨fun G => D.res (G*W),?_,?_,?_⟩
  · intro G H
    rw [add_mul,D.res_add]
  · intro A G
    rw [mul_assoc,D.res_along]
  · intro G i
    exact ⟨_,_,h G,(slice_coeff ..).symm⟩

theorem measure_monic (h : MonicY P m) (hm : 0 < m) (Q : Plane K) (N : ℕ) :
    ∃ M, Measure P Q m N M := by
  let D : Trace.Base K := ⟨P,m,hm,h⟩
  exact measure_of D Q fun G => whole h (D.low _) (D.dvd _) N

/-- Use one prepared denominator and one inverse of its complementary factor
    for every numerator. This gives exact linearity even beyond the precision N. -/
theorem measure_local (hd : (border P).natDegree = m) (hm : 0 < m)
    (hn : 0 < N) (Q : Plane K) : ∃ M, Measure P Q m N M := by
  let c := (border P).leadingCoeff
  let a := (MvPolynomial.C c : Plane K)
  let b : Plane K := MvPolynomial.C c⁻¹
  have hp := ne_zero_of_natDegree_gt (hm.trans_eq hd.symm)
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hab : a*b = 1 := by simp [a,b,← map_mul,hc]
  have hb : border (P*b) = unitLeading (border P) := by unfold b; rw [map_mul,border_C]; rfl
  obtain ⟨B,V,Z,hB,_,hv,hz⟩ := prepare (P := P*b) (by rw [hb]; exact unit_monic hp)
    (by rw [hb,unit_degree hp,hd]) hm hn
  obtain ⟨S,H,T,_,ht⟩ := prepare_num hB hv hm 1 N
  let D : Trace.Base K := ⟨B,m,hm,hB⟩
  apply measure_of (P := P) (Q := Q) D (Q*b*S)
  intro G
  let Y := G*(Q*b*S)
  have he : D.rem Y = Y - B*D.quot Y := rfl
  refine ⟨hB,D.low Y,V*a,G*Q*H+D.quot Y*V*a,Z*a,G*Q*T,?_,?_,?_⟩
  · unfold a
    rw [map_mul,hv,one_mul,border_C]
    exact ⟨0,C c⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hc,map_one]⟩
  · linear_combination a*hz - P*hab
  · change G*Q = D.rem Y*(V*a)+_+_
    rw [he]
    change G*Q = _ + (G*Q*H+D.quot Y*V*a)*B+_
    unfold Y
    linear_combination G*Q*ht - G*Q*S*V*hab

namespace Measure

variable (h : Measure P Q m N M)
include h

theorem zero : M 0 = 0 := by simpa using h.scalar 0 1

theorem neg (G : Plane K) : M (-G) = -M G := by simpa using h.scalar (-1) G

theorem sub (G H : Plane K) : M (G-H) = M G - M H := by
  rw [sub_eq_add_neg,h.add,h.neg,sub_eq_add_neg]

theorem mul (G : Plane K) (A : K[X]) : M (G * along A) = M G * A := by
  rw [mul_comm,h.scalar,mul_comm]

theorem constant (c : K) (G : Plane K) : M (MvPolynomial.C c * G) = C c * M G := by
  simpa only [along_C] using h.scalar (C c) G

theorem pad (n : ℕ) (G : Plane K) : M (x K^n * G) = X^n * M G := by
  simpa only [map_pow,along_X] using h.scalar (X^n) G

theorem sum {ι : Type*} (s : Finset ι) (G : ι → Plane K) :
    M (∑ z ∈ s, G z) = ∑ z ∈ s, M (G z) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add,ih]

theorem order (hg : x K^k ∣ G) : X^k ∣ M G := by
  obtain ⟨T,rfl⟩ := hg
  rw [h.pad]
  exact dvd_mul_right _ _

theorem agree (hg : x K^k ∣ G-H) : X^k ∣ M G-M H := by
  rw [← h.sub]
  exact h.order hg

theorem eq (hd : (border P).natDegree = m) (hm : 0 < m)
    (hi : i < N) (hv : AtIndex P (G*Q) m N i v) : (M G).coeff i = v :=
  unique hd hm (h.read G i) hv hi

end Measure

theorem measure_all (h : MonicY P m) (hm : 0 < m) (Q : Plane K) :
    ∃ M, ∀ N, Measure P Q m N M := by
  let D : Trace.Base K := ⟨P,m,hm,h⟩
  refine ⟨fun G => D.res (G*Q),fun N => ⟨?_,?_,?_⟩⟩
  · intro G H
    rw [add_mul,D.res_add]
  · intro A G
    rw [mul_assoc,D.res_along]
  · intro G i
    exact ⟨_,_,whole h (D.low _) (D.dvd _) N,(slice_coeff ..).symm⟩

theorem upper (h : Scene P Q R f l J) (hm : ∀ N, Measure P Q 60 N M)
    (hg : Bound (dir 1 1) G k) : (M G).natDegree ≤ 21+k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  obtain ⟨W,hw,he⟩ := Data.diagonal_test h.data.table.monic (by decide)
    h.data.table.first h.data.table.second hg (N := i+1) (i := i) (by omega)
  exact (hm (i+1)).eq h.data.table.monic.border_degree (by decide) (by omega) ⟨_,W,hw,he⟩

end J2.Five400
