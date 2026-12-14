module

public import J2.Poles.TripleRange

/-! # One orbit of nonzero roots on an integral outer face -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {P : Plane K} {p k m E : ℕ} {a : ℤ}

omit [CharZero K] in
theorem face_orbits (hp : 0 < p) (ht : Top (dir p 1) P a) :
    let g := faceCol (dir p 1) a P
    ∃ T, Orbits g T p (g.rootMultiplicity 0) := by
  let g := faceCol (dir p 1) a P
  have hg : g ≠ 0 := ht.faceCol_ne (by simp [hp.ne'])
  obtain ⟨f,hf,h₀⟩ := order_factor hg 0
  rw [map_zero,sub_zero] at hf
  let e := g.rootMultiplicity 0
  have he : g.coeff e ≠ 0 := by
    unfold e; rw [row_order_zero]
    exact coeff_natTrailingDegree_ne_zero.mpr hg
  obtain ⟨d,hmem,hy⟩ := profile_hit (i := 1) he
  have hw := (mem_face_iff.mp hmem).2
  rw [wt_dir,hy,mul_one] at hw
  have hs := expand_contract_of_support (f := f) hp (by
    intro i hi
    have hl : g.coeff (i+e) ≠ 0 := by
      conv_lhs => arg 1; rw [hf]
      rw [coeff_X_pow_mul]; exact hi
    obtain ⟨s,hs,hs'⟩ := profile_hit (i := 1) hl
    have hw' := (mem_face_iff.mp hs).2
    rw [wt_dir,hs',mul_one,Nat.cast_add] at hw'
    rw [← Int.natCast_dvd_natCast]
    refine ⟨(d 0:ℤ)-s 0,?_⟩
    linear_combination hw'-hw)
  have ho : Orbits g (contract p f) p e := by
    refine ⟨hp,?_,by rw [← hs]; exact hf⟩
    have hh := congrArg (eval 0) hs
    rw [expand_eval,zero_pow hp.ne'] at hh
    exact hh ▸ h₀
  exact ⟨_,ho⟩

theorem OuterOrders.one_orbit [IsAlgClosed K] (h : OuterOrders P m E)
    (hp : 0 < p) (hk : 0 < k) (hm : m = k+p*E) (hl : Level (dir p 1) P m)
    (h₀ : (faceCol (dir p 1) m P).rootMultiplicity 0 = k) :
    let g := faceCol (dir p 1) m P
    ∃ z : K, z ≠ 0 ∧ g.rootMultiplicity z = E ∧
      ∀ t : K, t ≠ 0 → 0 < g.rootMultiplicity t → t^p = z^p := by
  let g := faceCol (dir p 1) m P
  have hx : 0 < dir p 1 0 := by simpa
  have ht : Top (dir p 1) P m := top_of_mem (by simpa [Level] using hl) h.vertex (by simp [wt_idx])
  have hd : g.natDegree = m := by simpa [g] using hl.faceCol_degree h.vertex hx (by simp)
  have he := Nat.mul_pos hp h.ep
  have hg : Gaps 1 g := fun _ _ _ _ _ => by omega
  change g.rootMultiplicity 0 = k at h₀
  obtain ⟨z,hz,hz',_⟩ := hg.order_at_zero (ht.faceCol_ne hx.ne') (by omega)
  obtain ⟨T,ho⟩ := face_orbits hp ht
  change Orbits g T p (g.rootMultiplicity 0) at ho
  have hT : T.natDegree = E := by
    have := ho.total
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  have hs : g.rootMultiplicity z = E := by
    have hdv : E ∣ g.rootMultiplicity z := h.orders (by simp) hx.ne'
      (by rw [dir_zero,← Nat.cast_mul]; omega) ht z
    exact le_antisymm (by rw [ho.order hz]; exact (order_le_degree T _).trans_eq hT)
      (Nat.le_of_dvd hz' hdv)
  refine ⟨z,hz,hs,?_⟩
  intro t ht hpos
  by_contra hn
  have hu := Cover.two_orders ho.ne hn
  rw [ho.order hz] at hs
  rw [ho.order ht] at hpos
  omega

end J2.Poles
