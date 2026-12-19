module

public import J2.ThreeEightyFour.TwelveDepth

/-! # Two translation invariants of a quartic on the light arc -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B N D E S T R : K[X]} {P₄ P₃ P₂ P₁ P₀ : Plane K} {p : K[X]}


def invI {R : Type*} [CommRing R] (a b c d : R) :=
  8*a^2*d-4*a*b*c+b^3

def invH {R : Type*} [CommRing R] (a b c d e : R) :=
  64*a^3*e-16*a^2*c^2+16*a*b^2*c-3*b^4-16*a^2*b*d

omit [IsAlgClosed K] [CharZero K] in
theorem deep_invariants (h₃ : Light.Deep 8 8 P₃) (h₂ : Light.Deep 8 16 P₂)
    (h₁ : Light.Deep 8 24 P₁) (h₀ : Light.Deep 8 32 P₀) (P₄ : Plane K) :
    Light.Deep 8 24 (invI P₄ P₃ P₂ P₁) ∧
    Light.Deep 8 32 (invH P₄ P₃ P₂ P₁ P₀) := by
  constructor
  · exact ((h₁.dvd (dvd_mul_left _ _)).sub
      ((h₃.dvd (dvd_mul_left _ _)).mul h₂)).add (h₃.pow 3)
  · exact ((((h₀.dvd (dvd_mul_left _ _)).sub
      ((h₂.pow 2).dvd (dvd_mul_left _ _))).add
      (((h₃.pow 2).dvd (dvd_mul_left _ _)).mul h₂)).sub
      ((h₃.pow 4).dvd (dvd_mul_left _ _))).sub
      ((h₃.dvd (dvd_mul_left _ _)).mul h₁)

omit [IsAlgClosed K] [CharZero K] in
theorem deep_steps (h : Light.Deep 8 32 (translateY p U)) :
    let V := step 32 U
    let W := step 30 V
    let Y := step 28 W
    let Z := step 26 Y
    Light.Deep 8 24 (translateY p (invI Z (8*Y) (48*W) (192*V))) ∧
    Light.Deep 8 32 (translateY p (invH Z (8*Y) (48*W) (192*V) (384*U))) := by
  have h₁ := step_depth (n := 24) h 32
  have h₂ := step_depth (n := 16) h₁ 30
  have h₃ := step_depth (n := 8) h₂ 28
  dsimp only
  simp only [invI,invH,map_sub,map_add,map_mul,map_pow,map_ofNat]
  exact deep_invariants (h₃.dvd (dvd_mul_left _ _)) (h₂.dvd (dvd_mul_left _ _))
    (h₁.dvd (dvd_mul_left _ _)) (h.dvd (dvd_mul_left _ _)) _

omit [CharZero K] [IsAlgClosed K] in
private theorem pd (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv 0 (OfNat.ofNat n : Plane K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) n,MvPolynomial.pderiv_C]

set_option maxHeartbeats 1800000 in
omit [IsAlgClosed K] [CharZero K] in
theorem zoom_steps (hU : zoom 1 1 U = x K^24*pack A B N D E) :
    let V := step 32 U
    let W := step 30 V
    let Y := step 28 W
    let Z := step 26 Y
    zoom 1 1 (invI Z (8*Y) (48*W) (192*V)) =
      x K^78*vertical (384^3*invI A B N D) ∧
    zoom 1 1 (invH Z (8*Y) (48*W) (192*V) (384*U)) =
      x K^104*vertical (384^4*invH A B N D E) := by
  intro V W Y Z
  have hV : zoom 1 1 V =
      8*x K^24*vertical A+6*x K^26*vertical B+4*x K^28*vertical N+2*x K^30*vertical D := by
    rw [show V = step 32 U from rfl,step_zoom,hU]
    simp [radial,pack,vertical_dx]
    ring
  have hW : zoom 1 1 W =
      48*x K^24*vertical A+24*x K^26*vertical B+8*x K^28*vertical N := by
    rw [show W = step 30 V from rfl,step_zoom,hV]
    simp [radial,vertical_dx,pd (K := K)]
    ring
  have hY : zoom 1 1 Y =
      192*x K^24*vertical A+48*x K^26*vertical B := by
    rw [show Y = step 28 W from rfl,step_zoom,hW]
    simp [radial,vertical_dx,pd (K := K)]
    ring
  have hZ : zoom 1 1 Z =
      384*x K^24*vertical A := by
    rw [show Z = step 26 Y from rfl,step_zoom,hY]
    simp [radial,vertical_dx,pd (K := K)]
    ring
  simp only [invI,invH,map_add,map_sub,map_pow,map_mul,map_ofNat,hZ,hY,hW,hV,hU,pack]
  constructor <;> ring

theorem Attached.arc_lift (h : Attached P Q) :
    ∃ U : Plane K, ∃ p : K[X], zoom 1 1 U = x K^24*P ∧
      p.eval 0 ≠ 0 ∧ Light.Deep 8 32 (translateY p U) := by
  obtain ⟨U,V,f,J,z,a,b,g,_,_,hz,h₀,t,_,_,rfl,rfl⟩ := h.parent
  have hn : z ≠ 0 := by rintro rfl; omega
  obtain ⟨p,r⟩ := get_arc (z := z) (w := -z) g (by simpa using h₀)
  refine ⟨MvPolynomial.C a*center z U,p+C (-z),?_,by simp [r.zero,hn],?_⟩
  · rw [map_mul,zoom_eq t.first]
    simp [zoom,focus]
    ring
  · rw [map_mul]
    apply Light.Deep.dvd _ (dvd_mul_left _ _)
    have he := r.left
    rw [show center (-z) (translateY p (center z U)) =
        translateY (p+C (-z)) (center z U) by
      simp only [center,translateY,subst_subst,subst_x,subst_y,subst_along,subst_C,
        map_add,along_C]
      congr 2
      ring] at he
    exact he

theorem Attached.invariants (h : Attached P Q) (he : P = pack A B N D E) :
    (384^3*invI A B N D).natDegree ≤ 54 ∧
    (384^4*invH A B N D E).natDegree ≤ 72 := by
  obtain ⟨U,p,hu,hp,ha⟩ := h.arc_lift
  rw [he] at hu
  obtain ⟨di,dh⟩ := deep_steps ha
  obtain ⟨hi,hh⟩ := zoom_steps hu
  exact ⟨depth_degree (k := 3) hi hp di (by decide),
    depth_degree (k := 4) hh hp dh (by decide)⟩

end J2.ThreeEightyFour.Twelve
