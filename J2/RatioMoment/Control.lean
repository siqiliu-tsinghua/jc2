module

public import J2.RatioMoment.Balance
public import J2.PowerTrace.Site

/-! # The test count for a nonmonic crossing with a single heavy horizontal centre -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

variable {m E L d : ℕ}

structure Control (P Q : Plane K) (m E L : ℕ) : Prop where
  pos : 0 < m
  monic : (border P).Monic
  degree : (border P).natDegree = m
  vanish : ∀ {N i d : ℕ}, i < N → (∀ j < i, Quiet P Q N j) →
    L*m+(d+1)*E < i*m+E*m → AtIndex P (y K^d*Q) m N i 0

private theorem speed (hb : D+v*M = u*B) (he : L+u = n*(r*D)+e)
    (hh : L*(n*(r*B))+(j+1)*(n*(r*D)) < i*(n*(r*B))+n*(r*D)*(n*(r*B))) :
    (e+u*j)*B < i*B+v*((j+1)*M) := by
  apply Nat.lt_of_mul_lt_mul_left (a := n*r)
  zify at hh hb he ⊢
  linear_combination hh - n*r*B*he - n*r*(j+1)*hb

/-- The horizontal order inequality gives exactly the same condition on the
number of tests as the reverse table of a monic polynomial crossing. -/
theorem control (h : Horizontal P Q T r s A B) (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hv : 0 < v)
    (ht : Series (P^n) (Q^p) U V (n*(r*B)) u v e)
    (hb : D+v*M = u*B) (he : L+u = n*(r*D)+e)
    (hu : (border U).Monic) (hd : (border U).natDegree = n*(r*B)) :
    Control U V (n*(r*B)) (n*(r*D)) L := by
  have hm := Nat.mul_pos hn (Nat.mul_pos h.data.left_pos h.pos)
  refine ⟨hm,hu,hd,?_⟩
  intro N i d hi hq hh
  have h₀ := ((h.minimal.horizontal h.left).bound.slice_pow n).trans_ne (pow_ne_zero n h.top_orders.1)
  apply ht.read _ hv h₀ hi
  induction d using Nat.strong_induction_on with
  | h d ih =>
    refine only h ha hs hM hp hn (Below.of_monomials ?_) ht hv hi (speed hb he hh) ?_
    · intro j hj
      have := Nat.mul_le_mul_right (n*(r*D)) (show j+1 ≤ d+1 by omega)
      exact ih j hj (by omega)
    intro D W hw
    exact X_pow_dvd_iff.mpr fun j hj => (hq j hj).entry hm (by omega) hu hd hw

namespace Control

omit [CharZero K] in
theorem quiet (h : Control P Q m E L) (hi : i < N)
    (hs : ∀ j ≤ i, (∀ l < j, Quiet P Q N l) → Sparse P Q m N E L j) : Quiet P Q N i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hq (j : ℕ) (hj : j < i) : Quiet P Q N j :=
      ih j hj (by omega) (fun t ht => hs _ (by omega))
    obtain ⟨μ,d,hd,hh,hw⟩ := hs i le_rfl hq
    apply isolate h.pos hi h.monic h.degree hd hw
    intro j hj
    have := Nat.mul_le_mul_right E (show j+1 ≤ d by omega)
    exact h.vanish hi hq (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem test (h : Control P Q m E L) (hi : i < N)
    (hq : ∀ j < i, Quiet P Q N j) (hf : F.natDegree ≤ d)
    (hh : L*m+(d+1)*E < i*m+E*m) : AtIndex P (vertical F*Q) m N i 0 := by
  have hv : Probe P (vertical F*Q) (border P) m N i 0 := by
    refine Probe.zero_poly (d := d+1) ?_ (by omega)
    intro j hj
    have := Nat.mul_le_mul_right E (show j+1 ≤ d+1 by omega)
    obtain ⟨B,R,hw,he⟩ := h.vanish (d := j) hi hq (by omega)
    exact ⟨_,_,hw,hw.border_of_degree (by omega) h.monic h.degree one_ne_zero (by simp),he⟩
  obtain ⟨B,R,hw,_,he⟩ := hv
  exact ⟨_,_,hw,he⟩

end Control

end J2.RatioMoment
