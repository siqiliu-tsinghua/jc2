module

public import J2.TwoForty.Triple.Clear

/-! # The four residue classes in the terminal coordinates at the origin -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q L : Plane K} {t u : ℤ} {z β : K} {i j m n : ℕ}

abbrev Four (P : Plane K) (t : ℤ) := Grid P 1 4 t

theorem four_of (h : Four P u) (hd : 4 ∣ u-t) : Four P t := by
  intro w hw
  have hh := h w hw
  simp only [Nat.cast_ofNat] at hh ⊢
  omega

theorem four_add (h : Four P t) (g : Four Q t) : Four (P+Q) t :=
  fun w hw => (Finset.mem_union.mp (support_add hw)).elim (h w) (g w)

theorem four_sub (h : Four P t) (g : Four Q t) : Four (P-Q) t :=
  fun w hw => (Finset.mem_union.mp (support_sub _ P Q hw)).elim (h w) (g w)

theorem four_entry (h : Four P t) (hd : ¬ 4 ∣ (i:ℤ)-j-t) : (coeffX P i).coeff j = 0 := by
  rw [coeffX_coeff]
  by_contra hn
  have hh := h _ (mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hh
  omega

theorem four_unpad (h : Four (x K^n*P) u) (hd : 4 ∣ u-n-t) : Four P t := by
  intro w hw
  have hn : entry (x K^n*P) (w 0+n) (w 1) ≠ 0 := by
    rw [entry_pad,entry,idx_eta]
    exact mem_support_iff.mp hw
  have hh := h _ (mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hh
  omega

theorem view_grid (z β : K) (h : Congruent P 2 m) : Four (view z 0 β P) (2*m) := by
  have hx : Four (view z 0 β (x K)) 2 := by
    rw [view_x]
    exact (grid_x K 1 4).pow 2
  have hy : Four (view z 0 β (y K)) 2 := by
    have h₀ : Four (y K) (-1) := by
      intro w hw
      rw [y,support_X,Finset.mem_singleton] at hw
      simp [hw]
    have h₁ := grid_x K 1 4
    rw [view_y,map_zero,zero_mul,add_zero]
    exact ((grid_x K 1 4).pow 2).mul
      (four_add (four_add (grid_C _ _ _) (four_of ((grid_C _ _ _).mul (h₁.pow 4)) (by decide)))
        (four_of ((h₁.pow 5).mul h₀) (by decide)))
  intro w hw
  rw [P.as_sum,map_sum] at hw
  obtain ⟨d,hd,hw⟩ := Finset.mem_biUnion.mp (support_sum hw)
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,view_x,view_y,view_C] at hw
  rw [view_x] at hx
  rw [view_y] at hy
  have ht := h d hd
  unfold Nat.ModEq at ht
  exact four_of ((grid_C _ _ _).mul ((hx.pow (d 0)).mul (hy.pow (d 1)))) (by omega) w hw

theorem view_support (h : Congruent P 2 m) (he : view z 0 β P = x K^n*L)
    (ht : 4 ∣ (2*(m:ℤ)-n)-t) : Four L t := by
  have hh := view_grid z β h
  rw [he] at hh
  exact four_unpad hh ht

def shear (c : K) := subst (x K) (shiftY 3 c)

theorem shear_grid (h : Four P t) (c : K) : Four (shear c P) t :=
  h.shift (by decide : 4 ∣ 3+1) c

theorem shear_bound {a b : ℤ} (h : Bound (slope a) P b) (ha : 0 ≤ a) (c : K) :
    Bound (slope a) (shear c P) b :=
  h.subst (bound_x _ _) (bound_shiftY (by simp [slope];omega) c)

@[simp] theorem shear_border (P : Plane K) (c : K) :
    border (shear c P) = border P := by
  rw [shear,border_subst]
  simp [shiftY]

theorem shear_face {a b : ℤ} (h : Bound (slope a) P b) (ha : 0 ≤ a) (c : K) :
    face (slope a) b (shear c P) = face (slope a) b P := by
  have hx : IsWeightedHomogeneous (slope a) (x K) (slope a 0) :=
    isWeightedHomogeneous_X _ _ _
  have hy : IsWeightedHomogeneous (slope a) (y K) (slope a 1) :=
    isWeightedHomogeneous_X _ _ _
  have h₁ := ((bound_x K (slope a)).pow 3).C_mul c
  rw [shear,shiftY,h.face_subst (bound_x _ _) ((bound_y _ _).add
    (h₁.mono (by simp [slope];omega))),map_add,h₁.face_zero (by simp [slope];omega),
    add_zero,hx.weightedHomogeneousComponent_same,hy.weightedHomogeneousComponent_same,
    subst_id]

theorem clean (hg : Four L (-1)) (hb : Bound (slope 7) L 7)
    {u : K} (hu : u ≠ 0) (he : border L = Polynomial.C u*Polynomial.X) :
    ∃ c v, x K^6 ∣ shear c L-(C u*y K+C v*(x K^4*y K)) := by
  let p := entry L 3 0
  let q := entry L 4 1
  have hd : x K^6 ∣ L-(C u*(x K^0*y K^1)+C p*(x K^3*y K^0)+C q*(x K^4*y K^1)) := by
    have h₀ : entry L 0 1 = u := by rw [entry,← border_coeff,he];simp
    apply x_pow_dvd
    intro w hw
    have hw' := mem_support_iff.mp hw
    rw [← idx_eta w,← entry,entry_sub,entry_add,entry_add,entry_monomial,entry_monomial,
      entry_monomial] at hw'
    by_contra! hl
    have hh : 0 = w 0 ∧ 1 = w 1 ∨ 3 = w 0 ∧ 0 = w 1 ∨ 4 = w 0 ∧ 1 = w 1 := by
      by_contra! hn
      have hm : entry L (w 0) (w 1) ≠ 0 := by
        intro hz
        apply hw'
        rw [hz,ite_eq_right (by tauto),ite_eq_right (by tauto),ite_eq_right (by tauto)]
        simp
      rw [entry,idx_eta] at hm
      have h₁ := hg _ (mem_support_iff.mpr hm)
      have h₂ := hb _ (mem_support_iff.mpr hm)
      rw [wt_dir] at h₂
      omega
    rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [← ha,← hb,h₀,p,q] at hw'
  obtain ⟨T,ht⟩ := hd
  let c := -p/u
  have h₁ : u*c = -p := by unfold c; field_simp
  have h₂ := congrArg (C (σ := Fin 2)) h₁
  rw [map_mul,map_neg] at h₂
  have h₃ := congrArg (shear c) ht
  simp only [map_sub,map_add,map_mul,map_pow,shear,subst_y,subst_x,subst_C,shiftY] at h₃
  refine ⟨c,q,shear c T+C q*x K*C c,?_⟩
  unfold shear shiftY
  linear_combination h₃+x K^3*h₂

end J2.TwoForty.First
