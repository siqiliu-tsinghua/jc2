module

public import J2.TwinTwelve.Six
public import J2.Residue.WeightDescend
public import J2.Poles.Factors

/-! # Tracking the differential and an arbitrary weight down to the triple terminal angles -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {B R G W T : Plane K} {v w α β : K} {i j k l d e n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem unmoved (P Q : Plane K) : Carry P Q P Q 0 0 := by
  intro G m N i v _ h
  simpa using h

omit [CharZero K] [IsAlgClosed K] in
theorem either_root (hf : f.Monic) (hd : f.natDegree = n+n)
    (hz : f.rootMultiplicity z = n) (hw : f.rootMultiplicity w = n)
    (hne : z ≠ w) (ht : 0 < f.rootMultiplicity v) : v = z ∨ v = w := by
  have he := (rootMultiplicity_pos hf.ne_zero).mp ht
  rw [pair_roots hf hd hz hw hne,IsRoot,eval_mul,eval_pow,eval_pow,eval_sub,eval_sub,
    eval_X,eval_C,eval_C] at he
  exact (mul_eq_zero.mp he).imp (fun h => sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
    (fun h => sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))

omit [IsAlgClosed K] in
theorem Six.triple (h : Six P Q U V H z) (hw : 0 < (col H).rootMultiplicity w) :
    (col H).rootMultiplicity w = 3 := by
  have hn := h.split.col_ne h.tie.bp
  have hs : Supported 2 6 (col H) := fun _ => h.split.column_class h.tie.coprime
  obtain ⟨L,ho⟩ := hs.unit.orbits h.tie.bp (GD.unit_monic hn).ne_zero
  have hu := (GD.unit_order hn z).trans h.order
  have hv : (GD.unitLeading (col H)).rootMultiplicity (-z) = 3 := by
    rw [ho.order (neg_ne_zero.mpr h.ne),neg_sq,← ho.order h.ne,hu]
  have hh := (GD.unit_degree hn).trans (h.split.degree h.tie.bp)
  rw [← GD.unit_order hn] at hw ⊢
  rcases either_root (GD.unit_monic hn) hh hu hv
    (fun he => h.ne (by linear_combination he/2)) hw with rfl|rfl
  · exact hu
  exact hv

theorem Six.quiet (h : Six (center a P) (center a Q) U V H z)
    (hc : Carry (center a P) (center a Q) U V α T)
    (hv : Value (center a P) (center a (G*Q)) 12 192 i v)
    (he : x K^e ∣ test 5 2 a α (zoom 5 2 T) G) (hb : e ≤ 4) (hi : 2*i ≤ 36+e) :
    v = 0 := by
  by_cases hl : 2*i+55 < 90+e
  · exact hc.early hv (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second he hl (by omega)
  by_contra hn
  obtain ⟨W,he⟩ := he
  obtain ⟨w,t,k,ht,hk,hw,hu⟩ := hc.weight_child hv hn (by decide) (by decide) h.tie h.split
    he (j := 2*i+55-(90+e)) (M := 128) (by omega) (by omega) (by omega)
  have hh := h.triple (w := w) (by omega)
  rw [hh] at hw
  subst k
  have tie := Sixfold.three (h.chart.child h.tie h.cut h.split w hh (by decide))
  apply ht
  have hc' : Carry (center w (focus 5 2 12 U)) (center w (focus 5 2 18 V))
      (center w (focus 5 2 12 U)) (center w (focus 5 2 18 V)) 0 0 := unmoved _ _
  exact hc'.early hu (by decide) tie.ap tie.bp tie.first tie.second
    (d := 0) (by rw [pow_zero]; exact one_dvd _) (by omega) (by decide)

omit [CharZero K] in
theorem Halves.quiet (s : Halves (center a P) (center a Q) H z w)
    (hv : Value (center a P) (center a (G*Q)) 24 320 i v)
    (he : test 1 1 a 0 0 G = x K^d*W) (hb : d ≤ 2)
    (hi : i ≤ 31+d+e) (hs : e ≤ 2)
    (hl : ∀ {j t}, j ≤ 18+e → Value (center z (inner 2 a P))
      (center z (W*inner 3 a Q)) 12 192 j t → t = 0)
    (hr : ∀ {j t}, j ≤ 18+e → Value (center w (inner 2 a P))
      (center w (W*inner 3 a Q)) 12 192 j t → t = 0) :
    v = 0 := by
  have hc : Carry (center a P) (center a Q) (center a P) (center a Q) 0 0 := unmoved _ _
  have ht : test 1 1 a 0 (zoom 1 1 0) G = x K^d*W := by simpa using he
  by_cases hlt : i+23 < 36+d
  · exact hc.early hv (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second ⟨W,ht⟩
      (by omega) (by omega)
  by_contra hn
  obtain ⟨x,t,k,ht',hk,hx,hu⟩ := hc.weight_child hv hn (by decide) (by decide)
    s.tie s.split ht (j := i+23-(36+d)) (M := 192) (by omega) (by omega) (by omega)
  obtain ⟨hm,hd,_⟩ := s.split.normalized s.tie
  have he' := (GD.unit_order (s.split.col_ne s.tie.bp) w).trans s.second
  have he'' := (GD.unit_order (s.split.col_ne s.tie.bp) x).trans hx
  apply ht'
  rcases either_root hm hd s.order he' s.sep (v := x) (by omega) with rfl|rfl
  · rw [s.first] at hx
    subst k
    exact hl (by omega) hu
  rw [s.second] at hx
  subst k
  exact hr (by omega) hu

end J2.TwinTwelve
