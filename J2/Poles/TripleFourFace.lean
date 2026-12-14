module

public import J2.Poles.TripleFour
public import J2.Poles.SplitTriple
public import J2.Poles.SingleOrbit

/-! # The diagonal and quadratic faces at area exponent four -/

@[expose] public section
noncomputable section
namespace J2.Poles.OuterOrders
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {m E F n : ℕ} {J : K} (h : OuterOrders P m E) (hm : m = 3*E)
include h hm

theorem cap_large_four (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E)
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) (hn : J ≠ 0)
    (hc : n+4 = E+F) : Bound (axis 0) P E := by
  by_contra hu
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ := next_diagonal h.vertex hp hk (by omega) hu
  have he := h.ep
  have hL : v 0*E < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by positivity))
  have hf := ht.faceCol_ne (by omega)
  have hg := faceCol_gaps hy hx L P
  obtain ⟨a,_,ha,hu⟩ := hg.order_at_zero hf (by omega)
  have ha' := Nat.le_of_dvd ha (h.orders hy (by omega) hL ht a)
  have hv : v 0 = 2*v 1 := by
    by_contra hh
    have hg' : Gaps 3 (faceCol v L P) := by
      rcases lt_or_gt_of_ne hh with hv|hv
      · exact between (p := 1) hy (by simpa) (by simpa) le_rfl
      exact separated (p := 2) hy (by simpa)
    obtain ⟨t,_,ht',hv⟩ := hg'.order_at_zero hf (by omega)
    have := Nat.le_of_dvd ht' (h.orders hy (by omega) hL ht t)
    omega
  obtain ⟨z,hz,hdiv⟩ := outer_face_pole hj hn hc (by omega) (by norm_num; omega) hL ht
    (by omega) (by
      intro z heq
      by_cases hz : z = 0
      · subst z; omega
      have := hg.order_bound hz
      omega)
  have hz' : z ≠ 0 := by intro hz'; subst z; omega
  have hl' := Nat.le_of_dvd hz (h.orders hy (by omega) hL ht z)
  have heq : (faceCol v L P).rootMultiplicity z = E := by
    have := hg.order_bound hz'
    omega
  have hh : (2:ℤ)*(v 1*E) ∣ 7*(v 1*E) := by
    rw [heq,hl,hv] at hdiv
    push_cast at hdiv
    convert hdiv using 1 <;> ring
  exact absurd ((mul_dvd_mul_iff_right (mul_pos hy (Int.natCast_pos.mpr he)).ne').mp hh)
    (by decide)

theorem small_root (hp : Level (dir 1 1) P m)
    (ho : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E) :
    ∃ a : K, a ≠ 0 ∧ (faceCol (dir 1 1) m P).rootMultiplicity a = E := by
  let f := faceCol (dir 1 1) m P
  have he := h.ep
  have ht : Top (dir 1 1) P m := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  have hg : Gaps 1 f := fun _ _ _ _ _ => by omega
  change f.rootMultiplicity 0 = 2*E at ho
  obtain ⟨a,ha,hl,hu⟩ := hg.order_at_zero hn (by omega)
  have hdv : E ∣ f.rootMultiplicity a := h.orders (by decide) (by decide)
    (by rw [dir_zero,one_mul]; omega) ht a
  have := Nat.le_of_dvd hl hdv
  exact ⟨a,ha,show f.rootMultiplicity a = E by omega⟩

/-- The only possible nonzero roots of the half-slope face form one opposite pair. -/
theorem half_pair (hp : Level (dir 2 1) P m)
    (hk : (faceCol (dir 2 1) m P).rootMultiplicity 0 = E) :
    ∃ c : K, ∀ z : K, (faceCol (dir 2 1) m P).rootMultiplicity z ≤ E ∧
      ((faceCol (dir 2 1) m P).rootMultiplicity z = E → z = 0 ∨ z^2 = c) := by
  let f := faceCol (dir 2 1) m P
  have he := h.ep
  have ht : Top (dir 2 1) P m := top_of_mem (by simpa [Level] using hp)
    h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  change f.rootMultiplicity 0 = E at hk
  have hg : Gaps 2 f := nonintegral_gap (by decide : ¬ dir 2 1 0 ∣ dir 2 1 1)
  obtain ⟨z,hz,hv,hs⟩ := hg.order_at_zero hn (by omega)
  have hz' : f.rootMultiplicity z = E := by
    have := Nat.le_of_dvd hv (h.orders (by decide) (by decide)
      (by rw [dir_zero]; omega) ht z)
    change E ≤ f.rootMultiplicity z at this
    omega
  obtain ⟨T,hT⟩ := face_orbits (by decide : 0 < 2) ht
  change Orbits f T 2 (f.rootMultiplicity 0) at hT
  have ht' : T.natDegree = E := by have := hT.total; omega
  rw [hT.order hz] at hz'
  refine ⟨z^2,fun t => ?_⟩
  by_cases ht : t = 0
  · exact ⟨by rw [ht,hk],fun _ => .inl ht⟩
  change f.rootMultiplicity t ≤ E ∧ (f.rootMultiplicity t = E → _)
  rw [hT.order ht]
  refine ⟨(order_le_degree _ _).trans_eq ht',fun h' => .inr ?_⟩
  by_contra hn'
  have := Cover.two_orders hT.ne hn'
  omega

end J2.Poles.OuterOrders
