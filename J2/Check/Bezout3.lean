module

public import J2.Check.HornerPair

/-! # A three by three Bézout determinant computed by interpolation -/

@[expose] public section
noncomputable section
namespace J2.Check.Bezout3

variable {K L : Type*} [CommRing K] [CommRing L]

structure Coeffs (K : Type*) where
  c₀ : K
  c₁ : K
  c₂ : K
  c₃ : K

def eval (f : Coeffs K) (x : K) := f.c₀+f.c₁*x+f.c₂*x^2+f.c₃*x^3

/-- The symmetric Bézout matrix for a pair of cubics. -/
def det (a b c d e g : K) := a*d*g+2*b*c*e-d*c^2-g*b^2-a*e^2

def bezout (f g : Coeffs K) :=
  let c := f.c₃*g.c₀-f.c₀*g.c₃
  det (f.c₁*g.c₀-f.c₀*g.c₁) (f.c₂*g.c₀-f.c₀*g.c₂) c
    (f.c₂*g.c₁-f.c₁*g.c₂+c) (f.c₃*g.c₁-f.c₁*g.c₃) (f.c₃*g.c₂-f.c₂*g.c₃)

theorem det_zero (a b c d e g x y : K)
    (h₀ : a+b*x+c*y = 0) (h₁ : b+d*x+e*y = 0) (h₂ : c+e*x+g*y = 0) :
    det a b c d e g = 0 := by
  unfold det
  linear_combination (d*g-e^2)*h₀+(c*e-b*g)*h₁+(b*e-c*d)*h₂

theorem bezout_zero {f g : Coeffs K} {x : K} (hf : eval f x = 0) (hg : eval g x = 0) :
    bezout f g = 0 := by
  unfold eval at hf hg
  apply det_zero _ _ _ _ _ _ x (x^2)
  · linear_combination (f.c₁+f.c₂*x+f.c₃*x^2)*hg - (g.c₁+g.c₂*x+g.c₃*x^2)*hf
  · linear_combination (f.c₂+f.c₃*x)*hg-(g.c₂+g.c₃*x)*hf
  · linear_combination f.c₃*hg-g.c₃*hf

/-- Six times the coefficients, reconstructed from values at 0, 1, -1, 2. -/
def read (f : K → K) : Coeffs K :=
  let a := f 0
  let b := f 1
  let c := f (-1)
  let d := f 2+3*a-3*b-c
  ⟨6*a,3*(b-c)-d,3*(b+c-2*a),d⟩

def IsCubic (f : K → K) : Prop := ∃ v, ∀ x, f x = eval v x

theorem IsCubic.read_eval {f : K → K} (h : IsCubic f) (x : K) :
    eval (read f) x = 6*f x := by
  obtain ⟨v,hv⟩ := h
  simp only [read,hv,eval]
  ring

def obstruction (f g : K → K) := bezout (read f) (read g)

theorem common {f g : K → K} (hf : IsCubic f) (hg : IsCubic g)
    {x : K} (hp : f x = 0) (hq : g x = 0) : obstruction f g = 0 :=
  bezout_zero (x := x) (by rw [hf.read_eval,hp,mul_zero]) (by rw [hg.read_eval,hq,mul_zero])

def Coeffs.map (φ : K →+* L) (v : Coeffs K) : Coeffs L :=
  ⟨φ v.c₀,φ v.c₁,φ v.c₂,φ v.c₃⟩

theorem read_map (φ : K →+* L) {f : K → K} {g : L → L} (he : ∀ x, φ (f x) = g (φ x)) :
    (read f).map φ = read g := by
  simp only [read,Coeffs.map,map_add,map_mul,map_sub,map_ofNat,he,map_one,map_zero,map_neg]

theorem map (φ : K →+* L) {f g : K → K} {p q : L → L}
    (hf : ∀ x, φ (f x) = p (φ x)) (hg : ∀ x, φ (g x) = q (φ x)) :
    φ (obstruction f g) = obstruction p q := by
  rw [obstruction,obstruction,← read_map φ hf,← read_map φ hg]
  simp only [bezout,det,Coeffs.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

end J2.Check.Bezout3
