module

public import J2.FourClusters.Input
public import J2.Differential.Transport
public import J2.Light.Lift

/-! # Bounds on the corrected cube and the common terminal chart -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


/-- The physical translation before taking the terminal rows. The parameter
is still the parent's parameter, so the two outputs share the same curve. -/
structure View (P Q : Plane K) (b : K) (f : K[X]) (A B : Plane K) : Prop where
  base : f.eval 0 = b
  left : zoom 15 4 (translateY f P) = x K^135*A
  right : zoom 15 4 (translateY f Q) = x K^180*B

theorem path_arc {r s k t : ℕ}
    (path : Shifts r s t k (center b P) (center b Q) U V) :
    ∃ f : K[X], f.eval 0 = b ∧ U = translateY f P ∧ V = translateY f Q := by
  generalize hu : center b P = R at path
  generalize hv : center b Q = S at path
  induction path with
  | refl => exact ⟨C b,by simp,by rw [← hu]; simp [translateY,center],
      by rw [← hv]; simp [translateY,center]⟩
  | @push _ _ _ i w _ t _ _ _ ih =>
    obtain ⟨f,hf,rfl,rfl⟩ := ih
    refine ⟨C w*X^i+f,by simp [t.ap.ne',hf],?_,?_⟩ <;>
      simp [translateY,subst_subst,subst_along,shiftY,add_assoc]

theorem Site.view [CharZero K] (h : Site P Q a b l J) :
    ∃ f A B, View P Q b f A B ∧
      EndForm 3 4 3 4 (border A) (border B) (a*(b-l)) (4*(J/3)) := by
  obtain ⟨U,V,path,g,t⟩ := h.last
  have he := h.angle path g t
  obtain ⟨f,hf,rfl,rfl⟩ := path_arc path
  refine ⟨f,focus 15 4 9 (translateY f P),focus 15 4 12 (translateY f Q),
    ⟨hf,?_,?_⟩,he⟩
  · exact zoom_eq (show Bound (inward ↑(15:ℕ) ↑(4:ℕ)) _ (-↑(15*9:ℕ)) from t.first)
  · exact zoom_eq (show Bound (inward ↑(15:ℕ) ↑(4:ℕ)) _ (-↑(15*12:ℕ)) from t.second)

theorem zoom_move (P : Plane K) (f : K[X]) (c : K) (he : 4*i = 15+j) :
    zoom 15 4 (translateY (C c*X^i+f) P) =
      subst (x K) (shiftY j c) (zoom 15 4 (translateY f P)) := by
  simp only [zoom,translateY,subst_subst,map_add,map_mul,map_pow,along_C,along_X,
    subst_x,subst_y,subst_C,shiftY]
  simp only [Light.subst_along_arc]
  rw [← pow_mul,he,pow_add]
  ring_nf

theorem View.move (h : View P Q b f A B) (c : K) (he : 4*i = 15+j) :
    View P Q b (C c*X^i+f)
      (subst (x K) (shiftY j c) A) (subst (x K) (shiftY j c) B) := by
  refine ⟨by simp [show i ≠ 0 by omega,h.base],?_,?_⟩
  · rw [zoom_move _ _ _ he,h.left,map_mul,map_pow,subst_x]
  rw [zoom_move _ _ _ he,h.right,map_mul,map_pow,subst_x]

def Angular (A : Plane K) (n : ℕ) : Prop :=
  ∀ i j, entry A i j ≠ 0 → 15*j ≤ n+i ∧ 4 ∣ n+i+j

theorem angular (h : zoom 15 4 P = x K^n*A) : Angular A n := by
  intro i j he
  have ht := (entry_pad A i j n).trans_ne he
  rw [← h] at ht
  constructor
  · rw [← slice_coeff,slice_zoom] at ht
    by_contra! hl
    exact ht (X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega))
  have hh : i+n ≡ 15*j [MOD 4] := by
    by_contra h'
    exact ht (entry_zoom_zero P (by decide) h')
  rw [Nat.modEq_iff_dvd] at hh
  omega

theorem Angular.degree (h : Angular A (15*m)) (hi : i < 15) :
    (coeffX A i).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra he
  have := h i j he
  omega

theorem Site.simple (h : Site P Q a b l J) :
    (C a*((X-C b)^3*(X-C l))).rootMultiplicity l = 1 := by
  classical
  have he := mul_ne_zero (C_ne_zero.mpr h.hn)
    (mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero b)) (X_sub_C_ne_zero l))
  rw [rootMultiplicity_mul he,rootMultiplicity_C,zero_add,
    rootMultiplicity_mul (right_ne_zero_of_mul he),
    rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr h.sep.symm]),zero_add,
    rootMultiplicity_X_sub_C,ite_eq_left rfl]

theorem Site.expansion [CharZero K] (h : Site P Q a b l J) (f : K[X]) :
    ∃ F, Expansion 3 4 F ∧ x K^75 ∣ F 12 (translateY f P) (translateY f Q) := by
  have hh : Normalized 3 4 12 75 P Q (C a*((X-C b)^3*(X-C l))) := by
    refine ⟨by decide,by decide,by decide,?_,h.first,h.second,C J,C_ne_zero.mpr h.jn,
      MvPolynomial.C J,?_,border_C _⟩
    · exact mul_ne_zero (C_ne_zero.mpr h.hn)
        (mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero b)) (X_sub_C_ne_zero l))
    exact h.equation.trans (mul_comm _ _)
  obtain ⟨F,M,ef,_,T,he,_⟩ := hh.select_simple (by decide) (by decide) (by decide) h.simple
  refine ⟨F,ef,translateY f T,?_⟩
  rw [translateY,ef.move,he,map_mul,map_pow,subst_x]

theorem View.error [CharZero K] (h : View P Q b f A B) (s : Site P Q a b l J) :
    ∃ F, Expansion 3 4 F ∧ Angular (F 3 A B) 240 := by
  obtain ⟨F,ef,T,he⟩ := s.expansion f
  have hh := ef.zoom (b := 4) (D := 12) (m := 45) (d := 3) rfl h.left h.right
  rw [he,map_mul,map_pow,show zoom 15 4 (x K) = x K^4 by simp [zoom],← pow_mul,
    show 45*(3*4) = 4*75+240 by decide,pow_add,mul_assoc] at hh
  exact ⟨F,ef,angular (mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hh)⟩

end J2.FourClusters
