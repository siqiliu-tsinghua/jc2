module

public import J2.AxisFour.Curve
public import J2.Cover.Full
public import J2.CommonRow.Index

/-! # Descent of the last common index to the original polynomial axis -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial CommonRow

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}
variable {a b d e z : K} {P Q H : Plane K} {i j n u v D₀ m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}
variable {R S : Plane K} {f : K[X]} {g M l N E : ℕ}

omit [CharZero K] in
theorem coefficient (h : Bound (mixed u v) P (↑E)) (hv : 0 < v)
    (he : i+u*j = E) :
    entry (reindex (mixed u v) ↑E 1 P) i j = (border P).coeff j := by
  have hw : mixed u v = dir (-(v:ℤ)) u := by funext i; fin_cases i <;> simp
  rw [hw] at h ⊢
  rw [border_coeff]
  apply h.dir_entry (i := 0) (j := j) (by omega)
  rw [Nat.cast_zero,zero_mul,zero_add,mul_comm (j:ℤ),← Nat.cast_mul,← Nat.cast_add,he]

omit [CharZero K] in
theorem upper (h : Bound (mixed u v) P (↑E)) (hv : 0 < v)
    (hp : ∀ i j, entry (reindex (mixed u v) ↑E 1 P) i j ≠ 0 → N ≤ i)
    (he : E < N+u*(m+1)) : (border P).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  have hm := h _ (MvPolynomial.mem_support_iff.mpr (show P.coeff (idx 0 j) ≠ 0 by
    rwa [← border_coeff]))
  rw [wt_mixed,idx_left,idx_right,Nat.cast_zero,mul_zero,sub_zero,← Nat.cast_mul] at hm
  have hu : u*j ≤ E := by omega
  have hi := hp (E-u*j) j ((coefficient h hv (Nat.sub_add_cancel hu)).trans_ne hn)
  have : u*(m+1) ≤ u*j := Nat.mul_le_mul_left u hj
  omega

omit [CharZero K] in
theorem degree (h : Bound (mixed u v) P (↑(n*D₀:ℕ))) (hv : 0 < v) (hu : 0 < u)
    (hd : D₀ = u*k) (hf : f ≠ 0) (ho : f.rootMultiplicity 0 = k)
    (hp : border (reindex (mixed u v) (↑(n*D₀:ℕ)) 1 P) = f^n) :
    (border P).natDegree = n*k := by
  have he : n*D₀ = u*(n*k) := by rw [hd]; ring
  apply le_antisymm
  · exact upper h hv (N := 0) (fun _ _ _ => Nat.zero_le _) (by rw [Nat.mul_succ]; omega)
  apply le_natDegree_of_ne_zero
  rw [← coefficient h hv (i := 0) (by omega),entry,← border_coeff,hp]
  have hh := order_pow (z := 0) hf n
  rw [ho,row_order_zero] at hh
  rw [← hh]
  exact coeff_natTrailingDegree_ne_zero.mpr (pow_ne_zero _ hf)

omit [CharZero K] in
theorem last (hi : Index 2 3 D₀ N P Q f i) (hd : D₀ = u*k)
    (hu : 0 < u) (hk : 0 < k) (h₀ : f.rootMultiplicity 0 = k)
    (hz : k.Coprime (f.rootMultiplicity z)) : i = N := by
  refine hi.bound.eq_or_lt.resolve_right fun hl => hi.primitive hl ?_
  have hh := hi.dvd hl 0
  rw [hd,h₀] at hh
  obtain ⟨t,ht⟩ := Nat.dvd_of_mul_dvd_mul_right hk hh
  have ht' := hi.dvd hl z
  rw [hd,ht,Nat.mul_assoc] at ht'
  rw [hd,ht]
  exact mul_dvd_mul_left u (hz.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hu ht'))

theorem obstruction [IsAlgClosed K] (h : Branch P Q H z g 2 3 M m u v D₀ n l)
    (hk : k = 2 ∨ k = 4) (hd : D₀ = u*k) (ho : (col H).rootMultiplicity 0 = k)
    (hm : k < m) (ha : k.Coprime ((col H).rootMultiplicity a)) : False := by
  obtain ⟨α,β,J,hα,hβ,t⟩ := Cover.face_coordinates h
  rw [← reindex_C_mul,← reindex_C_mul] at t
  have hu := h.edge.up
  have hv := h.edge.pos
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = k := by
    rw [GD.unit_order h.col_ne,ho]
  obtain ⟨i,hi⟩ := index t (z := 0) (by omega) (by omega)
  have he := last hi hd hu (by omega) h₀ (z := a) (by rw [GD.unit_order h.col_ne]; exact ha)
  subst i
  obtain ⟨F,G,hF,hG,_⟩ := hi.witness
  have hp := h.leading_left.bound.C_mul α
  have hq := h.leading_right.bound.C_mul β
  refine cannot (degree hp hv hu hd t.monic.ne_zero h₀ t.first)
    (degree hq hv hu hd t.monic.ne_zero h₀ t.second) hk
    (regular h.minimal.keller hα hβ) hF ?_
  obtain ⟨hb,ht⟩ := hF.global hp hq 1
  rw [← ht] at hG
  refine upper hb hv (fun _ _ hn => hG.min hn) ?_
  rw [Nat.mul_succ u k,← hd]
  have := h.edge.sum
  omega

end J2.AxisFour
