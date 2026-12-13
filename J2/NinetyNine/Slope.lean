module

public import J2.NinetyNine.Focus

/-! # Both corners start with slope 1/3, with a genuine split only at order six -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine

variable {K : Type*} [Field K] {P Q R H : Plane K} {k a b d e l : ℕ}
  {J : K} {f : Polynomial K}

theorem six_slope (h : ChildStep 2 3 3 2 6 a b d e l)
    (ht : Sieve.survives 2 3 6 d e l = true) : a = 1 ∧ b = 3 ∧ d = 3 ∧ e = 5 := by
  have check : ∀ (i : Fin 3) (j : Fin 7) (n : Fin 6),
      let d := j.val*3-i.val*6
      let e := j.val*2-i.val
      0 < i.val → 0 < j.val → 0 < d → Nat.Coprime i.val j.val →
      d ∣ 9 → ¬d ∣ e → d < e*n.val → (j.val*n.val ≤ 6 ∨ n.val ≡ 6 [MOD j.val]) →
      Sieve.survives 2 3 6 d e n.val = true → i.val = 1 ∧ j.val = 3 := by decide +kernel
  have hd := h.weight
  have he := h.source
  have hm := h.denom
  have hp := h.dp
  have hh := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨l,h.smaller⟩
  dsimp only at hh
  rw [show b*3-a*6 = d by omega,show b*2-a = e by omega] at hh
  obtain ⟨ha,hb⟩ := hh h.ap h.bp h.dp h.coprime h.step h.fractional h.heavy h.mass ht
  omega

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem no_pure (h : Chart P Q 2 3 3 2 k) (hk : 3 ≤ k)
    (t : Tie P Q 2 3 k a b) (u : Cut 2 3 3 2 k a b d e)
    (hh : Split P Q H 2 3 k a b) (z : K) : (col H).rootMultiplicity z ≠ k := by
  intro hz
  have he := hh.integer t.bp t.coprime h.kp hz
  have hw := u.weight
  have h₀ := u.dp
  have h₁ := Nat.le_mul_of_pos_left k t.ap
  omega

theorem Cluster.six (h : Cluster 6 P Q R f J) :
    Tie P Q 2 3 6 1 3 ∧ Cut 2 3 3 2 6 1 3 3 5 ∧
      ∃ H : Plane K, Split P Q H 2 3 6 1 3 ∧ ∀ z : K, (col H).rootMultiplicity z ≠ 6 := by
  have hc := h.chart (by decide)
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.terminal he (hc.critical t u he) hc.bound (by decide)
    exact absurd ht (by decide)
  obtain ⟨H,hH⟩ := hc.split t u he
  have hm := no_pure hc (by decide) t u hH
  obtain ⟨z,l,v,_,hw⟩ := hc.descend t u he hH hm
  obtain ⟨rfl,rfl,rfl,rfl⟩ := six_slope v (hw.survives v.smaller.le)
  exact ⟨t,u,H,hH,hm⟩

theorem Cluster.eight (h : Cluster 8 P Q R f J) :
    Tie P Q 2 3 8 1 3 ∧ Cut 2 3 3 2 8 1 3 1 5 := by
  have hc := h.chart (by decide)
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.critical_eq he hc.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 1 3) (by omega)
    have hw := u.weight
    have hs := u.source
    rw [show d = 1 by omega,show e = 5 by omega] at u
    exact ⟨t,u⟩
  obtain ⟨H,hH⟩ := hc.split t u he
  obtain ⟨z,l,v,_,hw⟩ := hc.descend t u he hH (no_pure hc (by decide) t u hH)
  exact absurd (v.accept (hw.survives v.smaller.le)) (by decide +kernel)

theorem simple_six (h : Chart P Q 2 3 3 2 6) (t : Tie P Q 2 3 6 1 3)
    (u : Cut 2 3 3 2 6 1 3 3 5) (hh : Split P Q H 2 3 6 1 3)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ 6) (z : K) :
    (col H).rootMultiplicity z ≤ 1 := by
  by_contra! hl
  have hc := h.child t u hh z rfl (by omega)
  have hk := (order_le_degree (col H) z).trans_eq (hh.degree t.bp)
  by_cases hz : z = 0
  · subst z
    have hmod : (col H).rootMultiplicity 0 ≡ 6 [MOD 3] := by
      rw [row_order_zero]
      exact hh.column_class t.coprime (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (hh.col_ne t.bp))
    have hg := (grid_one P).zero_child t.first
    have hn := hm 0
    have ht := hc.gridTree hg ((grid_one Q).zero_child t.second) hk
    unfold Nat.ModEq at hmod
    rw [show (col H).rootMultiplicity 0 = 3 by omega] at ht
    exact absurd ht (by decide +kernel)
  · have hb := ((hh.column_gaps t.coprime).order_bound hz).trans_eq (hh.degree t.bp)
    have ht := hc.survives hk
    rw [show (col H).rootMultiplicity z = 2 by omega] at ht
    exact absurd ht (by decide +kernel)

theorem Cluster.split_six (h : Cluster 6 P Q R f J) :
    ∃ H : Plane K, Split P Q H 2 3 6 1 3 ∧ (col H).Separable := by
  classical
  obtain ⟨t,u,H,hH,hm⟩ := h.six
  refine ⟨H,hH,(Polynomial.nodup_roots_iff_of_splits (hH.col_ne t.bp)
    (IsAlgClosed.splits _)).mp (Multiset.nodup_iff_count_le_one.mpr ?_)⟩
  intro z
  rw [Polynomial.count_roots]
  exact simple_six (h.chart (by decide)) t u hH hm z

end J2.NinetyNine
