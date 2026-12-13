module

public import J2.Twin.Front
public import J2.OneFortyFour.Column

/-! # Tracing a fivefold column back to the preceding pair of clusters -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles

variable {K : Type*} [Field K] {P Q H U : Plane K} {z : K} {k l : ℕ}

open Polynomial in
theorem two_equal [IsAlgClosed K] {f : Polynomial K} (hk : 0 < k)
    (hn : f ≠ 0) (hd : f.natDegree = k+k) (hz : f.rootMultiplicity 0 = k)
    (ho : ∀ β : K, k ∣ f.rootMultiplicity β) :
    ∃ a t : K, a ≠ 0 ∧ t ≠ 0 ∧ f = Polynomial.C a*(Polynomial.X^k*(Polynomial.X-Polynomial.C t)^k) := by
  obtain ⟨g,hg,he⟩ := order_factor hn 0
  rw [hz,map_zero,sub_zero] at hg
  have hgn : g ≠ 0 := fun h => he (by rw [h,Polynomial.eval_zero])
  have hgd : g.natDegree = k := by
    rw [hg,natDegree_mul (monic_X_pow _).ne_zero hgn,natDegree_X_pow] at hd
    omega
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_root _ (show g.degree ≠ 0 by
    rw [degree_eq_natDegree hgn,hgd]; simp [hk.ne'])
  have hb : β ≠ 0 := by intro h; subst β; exact he hβ
  have ht := ho β
  rw [hg,rootMultiplicity_mul (hg ▸ hn),
    rootMultiplicity_eq_zero (by simp [IsRoot,hb] : ¬ ((Polynomial.X:Polynomial K)^k).IsRoot β),
    zero_add] at ht
  have hu := Nat.le_of_dvd ((rootMultiplicity_pos hgn).mpr hβ) ht
  obtain ⟨a,ha,ha'⟩ := full_multiplicity hgn hgd (le_antisymm ((order_le_degree g β).trans_eq hgd) hu)
  refine ⟨a,β,ha,hb,?_⟩
  rw [hg,ha',mul_left_comm]

open Polynomial in
theorem twin_factor [IsAlgClosed K] {f : Polynomial K}
    (hn : f ≠ 0) (hd : f.natDegree = 10) (hz : f.rootMultiplicity 0 = 5)
    (ho : ∀ β : K, 5 ∣ f.rootMultiplicity β) :
    ∃ a t : K, a ≠ 0 ∧ t ≠ 0 ∧ f = Polynomial.C a*(Polynomial.X^5*(Polynomial.X+Polynomial.C t)^5) := by
  obtain ⟨a,t,ha,ht,he⟩ := two_equal (by decide : 0 < 5) hn hd hz ho
  exact ⟨a,-t,ha,neg_ne_zero.mpr ht,by rw [map_neg,← sub_eq_add_neg,← he]⟩

open Polynomial in
theorem recover {f : Polynomial K} (hf : f ≠ 0) (r : ℕ) (a : K) :
    Polynomial.C a * f^r = Polynomial.C (a*f.leadingCoeff^r)*(GD.unitLeading f)^r := by
  rw [map_mul,map_pow,mul_assoc,← mul_pow,GD.unitLeading,mul_left_comm (Polynomial.C f.leadingCoeff),
    ← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf),map_one,mul_one]

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 60 2 3 20 5 5 1 5 4 k)
    (s : PositiveSide P Q U 2 3 60 50 10 20 5 6 1 l 10 5) :
    ∃ (A B : Plane K) (f : Polynomial K) (J : K), Front A B f J ∧
      Level (dir 1 1) A 20 ∧ Level (dir 1 1) B 30 ∧ f.rootMultiplicity (z^5) = k := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h.powers
  obtain ⟨a',b',ha',hb',he,hf⟩ := s.powers
  obtain ⟨J,hj,hJ⟩ := h.minimal.keller
  have ho (β : K) : 5 ∣ (col U).rootMultiplicity β :=
    h.inherit_step.order (later_mixed (by decide) (by decide : 1*5 < 6*1)) s.first
      he ha' s.nz (μ := fun F => ((col F).rootMultiplicity β:ℤ)) (Opposite.scales_col β) rfl
  obtain ⟨p,t,hp,ht,hU⟩ := twin_factor s.col_ne s.col_degree s.col_zero ho
  have hu : Bound (mixed 6 1) P (↑(20:ℕ)) := s.first.bound
  have hv : Bound (mixed 6 1) Q (↑(30:ℕ)) := s.second.bound
  have hw : Bound (mixed 5 1) P (↑(10:ℕ)) := h.leading_left.bound
  have hx : Bound (mixed 5 1) Q (↑(15:ℕ)) := h.leading_right.bound
  obtain ⟨h₃,h₄⟩ := Bound.consecutive (u := 5) hu hw (n := 10) rfl
  obtain ⟨h₅,h₆⟩ := Bound.consecutive (u := 5) hv hx (n := 15) rfl
  have hmon := GD.unit_monic h.col_ne
  have hd := (GD.unit_degree h.col_ne).trans h.col_degree
  obtain ⟨c,hc,ec,fc⟩ := scale (r := 2) (q := a*(col H).leadingCoeff^2) h₃ ht ha' hp hmon hd
    (by
      rw [show (5:ℤ)+1=6 from rfl,hu.border_reindex]
      change col (face (mixed 6 1) (↑(20:ℕ)) P) = _
      rw [show face (mixed 6 1) (↑(20:ℕ)) P = _ from he,map_mul,col_C,map_pow,hU])
    (by
      rw [show inner (2*5) _ = _ from h₄, hw.border_reindex]
      change col (face (mixed 5 1) (↑(10:ℕ)) P) = _
      rw [show face (mixed 5 1) (↑(10:ℕ)) P = _ from h₁,map_mul,col_C,map_pow,recover h.col_ne])
  obtain ⟨d,hd',ed,fd⟩ := scale (r := 3) (q := b*(col H).leadingCoeff^3) h₅ ht hb' hp hmon hd
    (by
      rw [show (5:ℤ)+1=6 from rfl,hv.border_reindex]
      change col (face (mixed 6 1) (↑(30:ℕ)) Q) = _
      rw [show face (mixed 6 1) (↑(30:ℕ)) Q = _ from hf,map_mul,col_C,map_pow,hU])
    (by
      rw [show inner (3*5) _ = _ from h₆,hx.border_reindex]
      change col (face (mixed 5 1) (↑(15:ℕ)) Q) = _
      rw [show face (mixed 5 1) (↑(15:ℕ)) Q = _ from h₂,map_mul,col_C,map_pow,recover h.col_ne])
  have ht' := hu.column
  rw [h.degrees.left] at ht'
  have hsrc : localJac 20 30 (reindex (mixed 6 1) 20 1 P) (reindex (mixed 6 1) 30 1 Q) =
      C (-1*J)*x K^45 := by simpa using column_source hu hv hJ
  have hh : Front (dilate t t c (reindex (mixed 6 1) 20 1 P))
      (dilate t t d (reindex (mixed 6 1) 30 1 Q)) (GD.unitLeading (col H)) (c*d*t*(-1*J)*t^45) :=
    ⟨ec,ed,h₃.dilate _ _ _,h₅.dilate _ _ _,fc,fd,by simp [hc,hd',ht,hj],
      localJac_dilate hsrc t t c d,hmon,hd,
      Clock_scaled h.col_clock (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h.col_ne)),
      by rw [GD.unit_order h.col_ne]; have := h.col_zero; omega⟩
  obtain ⟨A,B,hA,hB,hC⟩ := hh.lower (ht'.dilate _ _ _)
  exact ⟨A,B,_,_,hA,hB,hC,by rw [GD.unit_order h.col_ne,h.col_order]⟩

end J2.Twin
