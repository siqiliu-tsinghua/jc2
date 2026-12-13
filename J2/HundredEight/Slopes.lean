module

public import J2.Double.Focus
public import J2.Residue.Shifts

/-! # The remaining three direct branches and the child of the fourfold branch -/

@[expose] public section
noncomputable section
namespace J2.HundredEight

open Residue Double
variable {K : Type*} [Field K] {P Q R H : Plane K} {a b d e l : ℕ}
  {J : K} {f : Polynomial K}

theorem three_slope (h : ChildStep 2 3 6 5 3 a b d e l)
    (ht : Sieve.survives 2 3 3 d e l = true) : a = 3 ∧ b = 2 ∧ d = 3 ∧ e = 7 := by
  have check : ∀ (i : Fin 6) (j : Fin 4) (n : Fin 3),
      let d := j.val*6-i.val*3
      let e := j.val*5-i.val
      0 < i.val → 0 < j.val → 0 < d → Nat.Coprime i.val j.val →
      d ∣ 9 → ¬d ∣ e → e < 5*d → d < e*n.val → (j.val*n.val ≤ 3 ∨ n.val ≡ 3 [MOD j.val]) →
      Sieve.survives 2 3 3 d e n.val = true → i.val = 3 ∧ j.val = 2 := by decide +kernel
  have hd := h.weight
  have he := h.source
  have hm := h.denom
  have hp := h.dp
  have hh := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨l,h.smaller⟩
  dsimp only at hh
  rw [show b*6-a*3 = d by omega,show b*5-a = e by omega] at hh
  obtain ⟨ha,hb⟩ := hh h.ap h.bp h.dp h.coprime h.step h.fractional h.early h.heavy h.mass ht
  omega

theorem four_slope (h : ChildStep 2 3 4 3 4 a b d e l)
    (ht : Sieve.survives 2 3 4 d e l = true) : a = 1 ∧ b = 2 ∧ d = 4 ∧ e = 5 := by
  have check : ∀ (i : Fin 4) (j : Fin 5) (n : Fin 4),
      let d := j.val*4-i.val*4
      let e := j.val*3-i.val
      0 < i.val → 0 < j.val → 0 < d → Nat.Coprime i.val j.val →
      d ∣ 8 → ¬d ∣ e → e < 5*d → d < e*n.val → (j.val*n.val ≤ 4 ∨ n.val ≡ 4 [MOD j.val]) →
      Sieve.survives 2 3 4 d e n.val = true → i.val = 1 ∧ j.val = 2 := by decide +kernel
  have hd := h.weight
  have he := h.source
  have hm := h.denom
  have hp := h.dp
  have hh := check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨l,h.smaller⟩
  dsimp only at hh
  rw [show b*4-a*4 = d by omega,show b*3-a = e by omega] at hh
  obtain ⟨ha,hb⟩ := hh h.ap h.bp h.dp h.coprime h.step h.fractional h.early h.heavy h.mass ht
  omega

variable [CharZero K] [IsAlgClosed K]

theorem three (h : Strip 6 5 6 3 7 P Q R f J) :
    ∃ U V H : Plane K, Chart U V 2 3 6 5 3 ∧ Tie U V 2 3 3 3 2 ∧ Split U V H 2 3 3 3 2 ∧
      (col H).Separable ∧ Vanishes U V 6 40 8 := by
  classical
  have hr := h.vanish (E := 72) (F := 108) (i := 8) (u := 41) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : Vanishes P Q 6 40 8 := h.focus (by decide) (by decide) (by decide) (by decide)
    (by decide) hr (by intro j hj hj'; rw [show j = 2 by omega]; decide +kernel)
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨he,H,hH,hm⟩⟩ := (h.chart (by decide)).resolve
  · have ht := u.terminal he (h'.critical t u he) h'.bound (by decide)
    exact absurd ht (by decide)
  obtain ⟨_,_,v,_,hc⟩ := h'.descend t u he hH hm
  obtain ⟨rfl,rfl,rfl,rfl⟩ := three_slope v (hc.survives v.smaller.le)
  refine ⟨U,V,H,h',t,hH,?_,hw.shifts (by decide) path⟩
  refine (Polynomial.nodup_roots_iff_of_splits (hH.col_ne t.bp)
    (IsAlgClosed.splits _)).mp (Multiset.nodup_iff_count_le_one.mpr ?_)
  intro z
  rw [Polynomial.count_roots]
  by_cases hz : z = 0
  · subst z
    have hmod : (col H).rootMultiplicity 0 ≡ 3 [MOD 2] := by
      rw [row_order_zero]
      exact hH.column_class t.coprime (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (hH.col_ne t.bp))
    have hle := (order_le_degree _ 0).trans_eq (hH.degree t.bp)
    have := hm 0
    unfold Nat.ModEq at hmod; omega
  · have := ((hH.column_gaps t.coprime).order_bound hz).trans_eq (hH.degree t.bp)
    omega

theorem four (h : Column 4 3 8 4 P Q f J) (hw : Vanishes P Q 8 40 5) :
    ∃ H, Chart P Q 2 3 4 3 4 ∧ Tie P Q 2 3 4 1 2 ∧ Split P Q H 2 3 4 1 2 ∧
      Vanishes P Q 8 40 5 ∧ ∃ z : K, z ≠ 0 ∧ (col H).rootMultiplicity z = 2 := by
  have hc := h.chart (by decide)
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.terminal he (hc.critical t u he) hc.bound (by decide)
    exact absurd ht (by decide)
  obtain ⟨H,hH⟩ := hc.split t u he
  have hm (z : K) : (col H).rootMultiplicity z ≠ 4 := by
    intro hz
    have := hH.integer t.bp t.coprime hc.kp hz
    have := u.weight
    have := u.ap
    have := u.dp
    omega
  obtain ⟨_,_,v,_,h'⟩ := hc.descend t u he hH hm
  obtain ⟨rfl,rfl,rfl,rfl⟩ := four_slope v (h'.survives v.smaller.le)
  have hd := hH.degree t.bp
  obtain ⟨z,hz,hp⟩ := nonzero_order (hH.col_ne t.bp)
    (lt_of_le_of_ne (order_le_degree _ _) (hd.symm ▸ hm 0))
  have hl := ((hH.column_gaps t.coprime).order_bound hz).trans_eq hd
  refine ⟨H,hc,t,hH,hw,z,hz,?_⟩
  by_contra hn
  have h₁ : (col H).rootMultiplicity z = 1 := by omega
  exact absurd ((hc.child t u hH z h₁ (by decide)).survives le_rfl) (by decide +kernel)

theorem double_terminal (h : Chart P Q 2 3 4 5 2) :
    ∃ U V, Shifts 2 3 5 2 P Q U V ∧ Chart U V 2 3 4 5 2 ∧ Tie U V 2 3 2 5 3 := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨he,H,hH,hm⟩⟩ := h.resolve
  · have ht := u.critical_eq he h'.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 5 3) (by omega)
    exact ⟨U,V,path,h',t⟩
  obtain ⟨_,_,v,_,h'⟩ := h'.descend t u he hH hm
  exact absurd (v.accept (h'.survives v.smaller.le)) (by decide +kernel)

theorem seven_chart (hc : Chart P Q 2 3 4 3 7) : Tie P Q 2 3 7 1 2 := by
  obtain ⟨a,b,t⟩ := hc.tie
  obtain ⟨d,e,u⟩ := hc.cut t
  rcases u.bound.eq_or_lt with he|he
  · have ht := u.critical_eq he hc.bound (by decide)
    obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 1 2) (by omega)
    exact t
  obtain ⟨H,hH⟩ := hc.split t u he
  have hm (z : K) : (col H).rootMultiplicity z ≠ 7 := by
    intro hz
    have := hH.integer t.bp t.coprime hc.kp hz
    have := u.weight
    have := u.ap
    have := u.dp
    omega
  obtain ⟨_,_,v,_,h'⟩ := hc.descend t u he hH hm
  exact absurd (v.accept (h'.survives v.smaller.le)) (by decide +kernel)

theorem seven (h : Column 4 3 8 7 P Q f J) : Tie P Q 2 3 7 1 2 :=
  seven_chart (h.chart (by decide))

end J2.HundredEight
