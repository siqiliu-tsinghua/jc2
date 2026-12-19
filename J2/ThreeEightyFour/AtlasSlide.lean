module

public import J2.ThreeEightyFour.AtlasFree

/-! # Translate the free coordinate and eliminate one cubic term -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

def slide (t : K) := subst (x K+C t) (y K)

theorem Cap.slide_by {ω : Weight} (h : Cap ω P A Q) (hw : ω 0 = 1) (t : K) :
    Cap ω (slide t P) A Q := by
  have hx : Cap ω (x K+C t) (ω 0) (x K) := by
    refine ⟨(bound_x K _).add ((bound_C ω t).mono (by omega)),?_⟩
    rw [map_add,(bound_C ω t).face_zero (by omega),add_zero]
    exact (isWeightedHomogeneous_X K ω 0).weightedHomogeneousComponent_same
  have hy : Cap ω (y K) (ω 1) (y K) :=
    ⟨bound_y K _,(isWeightedHomogeneous_X K ω 1).weightedHomogeneousComponent_same⟩
  simpa [slide] using h.change hx hy 1

theorem NormalFaces.slide_by (h : NormalFaces F Y V D q w b) (t : K) :
    NormalFaces (slide t F) (slide t Y) (slide t V) (slide t D) q w b :=
  ⟨h.f.slide_by rfl t,h.g.slide_by rfl t,h.h.slide_by rfl t,h.det.slide_by rfl t,
    h.f₂.slide_by rfl t,h.g₂.slide_by rfl t,h.h₂.slide_by rfl t⟩

theorem slide_jac (t : K) (P Q : Plane K) :
    jac (slide t P) (slide t Q) = slide t (jac P Q) := by
  rw [slide,jac_subst,jac_add_left,jac_C_left,jac_x]
  simp [y]

theorem Brackets.slide_by (h : Brackets S I M D F Y V R e) (t : K) :
    Brackets (slide t S) (slide t I) (slide t M) (slide t D)
      (slide t F) (slide t Y) (slide t V) (slide t R) e := by
  have hy : slide t (y K) = y K := subst_y _ _
  refine ⟨by rw [h.m,map_add,map_sub,map_mul,map_ofNat,map_mul,map_mul,map_pow],
    by rw [h.i,map_add,map_sub,map_mul,map_mul,hy],
    by rw [h.s]; simp only [map_add,map_mul,map_sub,map_ofNat,map_pow,hy],
    by rw [← h.det,map_sub,map_pow,map_mul],?_⟩
  have ht : Bound (dir 1 1) (slide t (jac S D-C e*jac I M)) 5 :=
    h.bound.subst ((tx K).bound.add ((bound_C _ t).mono (by decide))) (bound_y K _)
  rw [map_sub,map_mul,show slide t (C e) = C e from subst_C _ _ _] at ht
  rw [slide_jac,slide_jac]
  exact ht

theorem Quartics.slide_by (h : Quartics F Y V q e w b) (t : K) :
    Quartics (slide t F) (slide t Y) (slide t V) q (e+t) w b := by
  obtain ⟨S,I,M,D,hb,hf⟩ := h.rows
  have hh := hb.slide_by t
  rw [show slide t (quarticLine q e) = quarticLine q (e+t) by
    simp [slide,quarticLine]; ring] at hh
  exact ⟨h.qn,h.wn,h.bn,_,_,_,_,hh,hf.slide_by t⟩

theorem Quartics.pin [CharZero K] (h : Quartics F Y V q e w b) :
    ∃ (s : K) (B a c d f g : K), slide s F = baseF K+tail7 0 B a c d f g := by
  obtain ⟨S,I,M,D,_,hf⟩ := h.rows
  obtain ⟨r,B,a,c,d,f,g,hh⟩ := hf.free_f
  let s := r/2
  have hr : (C r : Plane K) = 2*C s := by
    rw [show r = 2*s by unfold s; ring,map_mul,map_ofNat]
  refine ⟨s,B+2*s,a,c,d+r*s-s^2,f+B*s+s^2,g+a*s,?_⟩
  rw [hh]
  simp only [slide,baseF,tail7,map_add,map_mul,map_pow,map_sub,map_one,subst_x,subst_y,
    subst_C,map_zero,map_ofNat,hr]
  ring

end J2.ThreeEightyFour.Atlas
