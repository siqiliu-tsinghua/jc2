module

public import J2.IntegralAxis.Bend
public import J2.IntegralAxis.Center
public import J2.Sixfold.Shift
public import J2.Poles.Forced

/-! # A common cubic and quartic polynomial model for both integral terminal orbits -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {R f : Polynomial K}
  {e p m n c k : ℕ} {a t b z J : K}

structure Shape (e k : ℕ) (P : Plane K) : Prop where
  bound : Bound (axis 0) P e
  degree : (coeffX P e).natDegree = e*k
  low : ∀ i, i ≠ e → (coeffX P i).natDegree < e*k

structure Model (p k : ℕ) (P Q : Plane K) (R : Polynomial K) (J : K) : Prop where
  degree : R.natDegree = p
  jn : J ≠ 0
  source : jac P Q = C J*(y K+along R)^(k-2)
  first : Shape 3 k P
  second : Shape 4 k Q
  centered : Centered P k

theorem shape_of_bound (hp : 0 < p)
    (hm : 2 ≤ m) (hl : Level (dir 1 1) P (e*m)) (hs : Side m p (e*m) P)
    (he : m = p*k+1) (hn : 0 < e*k)
    (hb : Bound (axis 0) (fold R (chart p (e*m) P)) e)
    (hf : border P = f^e) (hu : f ≠ 0) (ho : f.rootMultiplicity 0 = 1) :
    Shape e k (fold R (chart p (e*m) P)) := by
  have hi : e*m = p*(e*k)+e := by rw [he]; ring
  have hh := chart_rim hs hm (by simpa [Level] using hl) hp hi hf hu ho
  obtain ⟨h₁,h₂,h₃⟩ := hh.folded R
  let U := fold R (chart p (e*m) P)
  have hd (i j : ℕ) (hx : (coeffX U i).coeff j ≠ 0) : j ≤ e*k := by
    rw [coeffX_coeff] at hx
    have he' := h₁ _ (mem_support_iff.mpr hx)
    rw [wt_axis,idx_right] at he'
    omega
  refine ⟨hb,?_,?_⟩
  · apply le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [coeffX_coeff]; exact h₂))
    intro j hj
    by_contra hx
    exact hj.not_ge (hd e j hx)
  intro i hne
  apply lt_of_le_of_lt (b := e*k-1) _ (by omega)
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hx
  have := hd i j hx
  rw [show j = e*k by omega,coeffX_coeff] at hx
  exact hne (h₃ i hx)

variable [CharZero K]

theorem UnitFace.model_of_bounds (h : UnitFace 3 4 m c p P Q f J)
    (hp : 0 < p) (hd : R.natDegree = p)
    (hP : Bound (axis 0) (fold R (chart p (3*m) P)) 3)
    (hQ : Bound (axis 0) (fold R (chart p (4*m) Q)) 4)
    (ho : f.rootMultiplicity 0 = 1) (he : m = p*k+1) (hk : 2 ≤ k)
    (hc : c = 2+(p*(k-2)+(p-1))) :
    ∃ F G L, Model p k F G R L := by
  have hm : 2 ≤ m := by have := Nat.mul_pos hp (show 0 < k by omega); omega
  have h₁ := h.low
  have h₂ := h.high
  simp only [Level,dir_one,mul_one] at h₁ h₂
  have hj := chart_source hp h₁ h₂ h.a.grid h.b.grid h.equation
    (k := k-2) (by rw [add_assoc,← hc,Nat.sub_add_cancel h.bound,add_mul])
  refine ⟨_,_,_,hd,neg_ne_zero.mpr (div_ne_zero h.jn (Nat.cast_ne_zero.mpr hp.ne')),
    fold_source R hj,?_,?_,?_⟩
  · exact shape_of_bound hp hm h.low h.a he (by omega) hP
      h.first h.monic.ne_zero ho
  · exact shape_of_bound hp hm h.high h.b he (by omega) hQ
      h.second h.monic.ne_zero ho
  obtain ⟨T,hT⟩ := h.a.arc
  have hw := read_chart_zero h₁ h.a.grid hp he R hT
  exact hw.centered (l := p*k) hp (by simp [x,y,along_dy]) rfl hP

theorem UnitFace.model (h : UnitFace 3 4 m c p P Q f J)
    (ha : a ≠ 0) (hr : Bend p a t b R) (ht : Tie (near a t b P) (near a t b Q) 3 4 k p 1)
    (ho : f.rootMultiplicity 0 = 1) (he : m = p*k+1) (hk : 2 ≤ k)
    (hc : c = 2+(p*(k-2)+(p-1))) :
    ∃ F G L, Model p k F G R L := by
  refine h.model_of_bounds ht.ap hr.degree ?_ ?_ ho he hk hc
  · exact hr.bound ha ht.ap h.low h.a.grid (n := 3*k) (by rw [he]; ring)
      (by simpa using ht.first)
  · exact hr.bound ha ht.ap h.high h.b.grid (n := 4*k) (by rw [he]; ring)
      (by simpa using ht.second)

variable [IsAlgClosed K]

theorem four (h : Branch P Q H z 65 3 4 52 13 13 3 13 10 4) :
    ∃ (U V : Plane K) (R : Polynomial K) (J : K), Model 3 4 U V R J := by
  obtain ⟨U,V,L,g⟩ := unit h (γ := 16) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 3 1) (by decide)
  obtain ⟨t,b,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  obtain ⟨F,G,L',hM⟩ := g.model hz (cubic hz t b) tie h₀ rfl (by decide) rfl
  exact ⟨_,_,_,_,hM⟩

theorem five (h : Branch P Q H z 66 3 4 55 11 11 2 11 9 5) :
    ∃ (U V : Plane K) (R : Polynomial K) (J : K), Model 2 5 U V R J := by
  obtain ⟨U,V,L,g⟩ := unit h (γ := 13) rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 1) (by decide)
  obtain ⟨t,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  have hh (F : Plane K) : subst (x K) (shiftY 1 t) (center a F) = near a t 0 F := by
    simp [near,OneForty.near,shiftY]
  rw [hh,hh] at tie
  obtain ⟨F,G,L',hM⟩ := g.model hz (quadratic hz t) tie h₀ rfl (by decide) rfl
  exact ⟨_,_,_,_,hM⟩

end J2.IntegralAxis
