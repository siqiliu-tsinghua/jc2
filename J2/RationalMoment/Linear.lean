module

public import J2.RationalMoment.Exterior
public import J2.Residue.LinearWeight

/-! # Linear factors for exterior probes at a prescribed number of roots -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z : K} {w : Weight}
    {k l i j m n : ℕ} {L : ℤ}

/-- Remove j groups of d coincident roots from an exterior column.
Only the omitted groups are lost in the estimate for the zoom of G. -/
theorem linear_tests {d : ℕ} (hd : 0 < d) (hf : f ≠ 0)
    (ho : ∀ z, d ∣ f.rootMultiplicity z) (hj : d*j ≤ f.natDegree) :
    ∃ G : Plane K, MonicY G j ∧ Bound (dir 1 1) G j ∧ ∀ z : K, ∃ r : ℕ,
      x K^r ∣ zoom 1 1 (center z (reindex (dir 1 1) j 1 G)) ∧
      f.rootMultiplicity z+d*j ≤ f.natDegree+d*r := by
  classical
  induction j generalizing f with
  | zero =>
    have hm : MonicY (y K^0) 0 := ⟨bound_y_pow K _,by rw [slice_y_pow]; simp⟩
    refine ⟨_,hm,((bound_y K _).pow 0).mono (by simp),fun z => ⟨0,by simp,?_⟩⟩
    simpa using order_le_degree f z
  | succ j ih =>
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by
      rw [degree_eq_natDegree hf]; simp; exact (Nat.mul_pos hd (by omega)).trans_le hj |>.ne')
    have he := Nat.le_of_dvd ((rootMultiplicity_pos hf).mpr ha) (ho a)
    obtain ⟨H,hH⟩ := (le_rootMultiplicity_iff hf).mp he
    have hn := pow_ne_zero d (X_sub_C_ne_zero a)
    have hH' := right_ne_zero_of_mul (hH ▸ hf : (X-C a)^d*H ≠ 0)
    have hs (t : K) : f.rootMultiplicity t =
        (if t = a then d else 0)+H.rootMultiplicity t := by
      rw [hH,rootMultiplicity_mul (mul_ne_zero hn hH'),order_pow (X_sub_C_ne_zero _),
        rootMultiplicity_X_sub_C]
      by_cases e : t = a <;> simp [e]
    have hv : f.natDegree = d+H.natDegree := by
      rw [hH,natDegree_mul hn hH',natDegree_pow,natDegree_X_sub_C,mul_one]
    have ht (z : K) : d ∣ H.rootMultiplicity z := by
      have hl := ho z
      rw [hs] at hl
      split at hl
      · exact (Nat.dvd_add_right (dvd_refl _)).mp hl
      simpa using hl
    rw [Nat.mul_succ] at hj
    obtain ⟨T,hm,hb,hr⟩ := ih hH' ht (by omega)
    let W := y K-MvPolynomial.C a*x K
    have hW : MonicY W 1 := by
      rw [show W = moveY (C a*X) by simp [W,moveY]]
      exact ⟨bound_moveY _,slice_moveY _⟩
    have h₁ : Bound (dir 1 1) W 1 := (bound_y K _).sub ((bound_x K _).C_mul a)
    have h₂ : reindex (dir 1 1) 1 1 W = y K-MvPolynomial.C a := by
      have hx := reindex_x K (dir 1 1)
      have hy := reindex_ypow K (dir 1 1) 1
      norm_num at hx hy
      unfold W
      rw [map_sub,reindex_C_mul,hx,hy,mul_one]
    refine ⟨T*W,hm.mul hW,by rw [Nat.cast_succ]; exact hb.mul h₁,?_⟩
    intro z
    obtain ⟨r,hv',hle⟩ := hr z
    rw [Nat.cast_succ,hb.reindex_mul h₁,h₂,map_mul,map_mul,hs,Nat.mul_succ]
    by_cases hz : z = a
    · subst z
      refine ⟨r+1,?_,by rw [ite_eq_left rfl,Nat.mul_succ]; omega⟩
      rw [pow_add]
      exact mul_dvd_mul hv' (zoom_factor (G := y K-MvPolynomial.C a) (z := a) (by simp))
    exact ⟨r,dvd_mul_of_dvd_left hv' _,by rw [ite_eq_right hz]; omega⟩

theorem OuterFifteen.test [CharZero K] (h : OuterFifteen P Q f J)
    (hp : CornerBound (dir 1 1) P 10 30) (hj : j ≤ 3) :
    ∃ G : Plane K, MonicY G j ∧ Bound (dir 1 1) G j ∧ ∀ z k t,
      WeightedPole (reindex (dir 1 1) 40 1 P) (reindex (dir 1 1) j 1 G) 30 t z k →
      (j:ℤ) < t := by
  obtain ⟨ht,hd⟩ := h.corner (by decide) hp
  norm_num [wt_idx] at ht hd
  obtain ⟨G,hm,hb,hs⟩ := linear_tests (j := j) (by decide : 0 < 10)
    (ht.faceCol_ne (by decide)) (h.orders (by decide) (by decide) (by decide) ht) (by omega)
  refine ⟨G,hm,hb,?_⟩
  intro z k t hu
  obtain ⟨hk,hl⟩ := h.inner hp hu.order hu.pos
  obtain ⟨r,hr,he⟩ := hs z
  have ho := hu.order
  rw [ht.bound.border_reindex] at ho
  change (faceCol (dir 1 1) 40 P).rootMultiplicity z = k at ho
  rw [hd,ho] at he
  by_contra! hn
  simp at hk
  exact hu.kill (by decide : 0 < 1) (by decide : 0 < 1) (by omega) (by simpa using hl)
    hr (by rcases hk with rfl|rfl|rfl <;> omega)

end J2.Poles
