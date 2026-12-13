module

public import J2.Local.Equation

/-! # True splitting at a nonterminal cut -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K}
  {r s D c k a b d e l : ℕ}

theorem Cut.dvd_excess (u : Cut r s D c k a b d e)
    (heq : e*k = d*l) (hpos : 1 < l) (hm : 1 ≡ l [MOD b]) : d ∣ c*k-D := by
  have hl := (Nat.modEq_iff_dvd' hpos.le).mp hm
  obtain ⟨n,hn⟩ := hl
  have he : b*(c*k-D) = b*(d*n) := by
    have h₀ := u.weight
    have h₁ := u.source
    have hh : d*(l-1) = b*(c*k-D) := by
      rw [Nat.mul_sub,mul_one,← heq,Nat.mul_sub,← mul_assoc,← h₁,← h₀,add_mul]
      omega
    rw [← hh,hn]; ring
  exact ⟨n,Nat.mul_left_cancel u.bp he⟩

/-- The child uses the same exponents r,s also for a root at zero.
For a nonzero root the orbit may have conjugate copies. -/
theorem Chart.child [CharZero K] (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hH : Split P Q H r s k a b)
    (z : K) (hz : (col H).rootMultiplicity z = l) (hl : d < e*l) :
    Chart (centerFace (inward a b) (-((a:ℤ)*(r*k : ℕ))) 1 z P)
      (centerFace (inward a b) (-((a:ℤ)*(s*k : ℕ))) 1 z Q) r s d e l := by
  obtain ⟨α,β,hα,hβ,hP,hQ⟩ := hH.powers
  have hn := hH.col_ne t.bp
  refine ⟨h.left,h.right,h.coprime,u.dp,hl,u.bound,
    starts_reindex t.first hα hP hn hz,starts_reindex t.second hβ hQ hn hz,?_⟩
  obtain ⟨J,hJ,hj⟩ := h.equation
  have h₀ := inward_source t.first t.second hj
  rw [u.external,u.external] at h₀
  have he : -((a:ℤ)*(r*k : ℕ)) + -((a:ℤ)*(s*k : ℕ)) + a +
      b * ↑((r+s)*D-c : ℕ) = ↑((r+s)*d-e : ℕ) := by
    have hn := u.diff h.bound
    rw [inward_zero,inward_one] at hn
    rw [Nat.cast_sub u.bound]
    linear_combination -hn
  rw [he,Int.toNat_natCast] at h₀
  have hb : ((b:ℤ):K) ≠ 0 := Int.cast_ne_zero.mpr (by have := t.bp; omega)
  exact ⟨_,mul_ne_zero hb hJ,centerFace_source h₀ z⟩

theorem Split.column_class (h : Split P Q H r s k a b) (hc : Nat.Coprime a b)
    {j : ℕ} (hj : (col H).coeff j ≠ 0) : j ≡ k [MOD b] := by
  obtain ⟨m,hm,rfl⟩ := profile_hit (i := 1) hj
  have hle := h.height.bound _ hm
  rw [wt_axis] at hle
  apply (Nat.modEq_iff_dvd' (by omega : m 1 ≤ k)).mpr
  apply hc.symm.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,← h.shape hm,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

theorem Split.column_gaps (h : Split P Q H r s k a b) (hc : Nat.Coprime a b) :
    Gaps b (col H) := by
  intro i j hi hj hlt
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp
    ((h.column_class hc hi).trans (h.column_class hc hj).symm)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  omega

theorem Split.root_options [CharZero K] (h : Split P Q H r s k a b)
    (hc : Nat.Coprime a b) (hb : 0 < b) (z : K) :
    b * (col H).rootMultiplicity z ≤ k ∨ (col H).rootMultiplicity z ≡ k [MOD b] := by
  by_cases hz : z = 0
  · subst z
    rw [row_order_zero]
    exact Or.inr (h.column_class hc
      (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (h.col_ne hb)))
  · exact Or.inl (((h.column_gaps hc).order_bound hz).trans_eq (h.degree hb))

/-- Arithmetic obligations for one genuine split. -/
structure ChildStep (r s D c k a b d e l : ℕ) : Prop extends Cut r s D c k a b d e where
  early : e < (r+s)*d
  denom : b ≤ k
  step : d ∣ c*k-D
  fractional : ¬d ∣ e
  mass : b*l ≤ k ∨ l ≡ k [MOD b]
  smaller : l < k
  heavy : d < e*l

variable [CharZero K] [IsAlgClosed K]

theorem Chart.descend (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    ∃ (z : K) (l : ℕ), ChildStep r s D c k a b d e l ∧ (col H).rootMultiplicity z = l ∧
      Chart (centerFace (inward a b) (-((a:ℤ)*(r*k : ℕ))) 1 z P)
        (centerFace (inward a b) (-((a:ℤ)*(s*k : ℕ))) 1 z Q) r s d e l := by
  obtain ⟨S,hc,hmod⟩ := h.clock t u hH
  have hf := hH.degree t.bp
  have hpos : 0 < (col H).natDegree := hf.symm ▸ h.kp
  have hS : 1 < S.natDegree := by
    by_contra! hle
    obtain ⟨z,hz⟩ := hc.linear_root hpos hle
    exact hm z (hz.trans hf)
  have hnd : ¬d ∣ e := by
    intro hd
    obtain ⟨z,hz⟩ := hc.one_root_of_dvd hpos hd
    exact hm z (hz.trans hf)
  have hdeg := hc.degree hpos hS
  rw [hf] at hdeg
  have hd := u.dvd_excess hdeg hS hmod
  obtain ⟨z,hz⟩ := hc.heavy (by rw [hf]; exact u.excess h.heavy)
  have hl := lt_of_le_of_ne ((order_le_degree (col H) z).trans_eq hf) (hm z)
  exact ⟨z,_,⟨u,hlt,hH.width t.ap t.bp t.coprime,hd,hnd,hH.root_options t.coprime t.bp z,hl,hz⟩,rfl,h.child t u hH z rfl hz⟩

end J2
