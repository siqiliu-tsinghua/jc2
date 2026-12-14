module

public import J2.TwoForty.Eleven.System

/-! # Change of coefficients for the angular system -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

variable {R : Type*} [CommRing R] {a b : R} {p q r : Params R} {f g h : Seq R}
    {x y z u v w : R} {n i j : ℕ}


variable {S : Type*} [CommRing S] (φ : R →+* S)

def Params.map (φ : R →+* S) (p : Params R) : Params S :=
  ⟨φ ∘ p.main,φ p.u,φ p.v,φ p.s⟩

def Four.map (φ : R →+* S) (p : Four R) : Four S :=
  ⟨φ ∘ p.a,φ ∘ p.b,φ ∘ p.c,φ ∘ p.d⟩

theorem high_map (f : Seq R) (p : Params R) (i : ℕ) :
    high (φ ∘ f) (p.map φ) i = φ (high f p i) := by
  simp only [high,Params.map,Function.comp_apply,map_sum,map_mul,map_add,map_sub,map_natCast,
    map_ofNat,apply_ite φ,map_zero]

theorem two_map (n : ℕ) (f : Seq R) (p : Params R) (i : ℕ) :
    rowTwo n (φ ∘ f) (p.map φ) i = φ (rowTwo n f p i) := by
  simp only [rowTwo,step,upper,Params.map,Function.comp_apply,map_sum,map_mul,map_add,map_sub,
    map_natCast,map_ofNat,map_one]

theorem three_map (n : ℕ) (f : Seq R) (p : Params R) (i : ℕ) :
    rowThree n (φ ∘ f) (p.map φ) i = φ (rowThree n f p i) := by
  simp only [rowThree,two_map,step,Function.comp_apply,map_mul,map_add,map_sub,
    map_natCast,map_ofNat,map_one,apply_ite φ,map_zero]
  rfl

theorem series_map (n : ℕ) (f : Seq R) (p : Params R) :
    series n (φ ∘ f) (p.map φ) = (series n f p).map φ := by
  unfold series Four.map
  congr 1
  · ext i; simp [step,map_ofNat]
  · exact funext (two_map φ n f p)
  · exact funext (three_map φ n f p)

theorem conv_map (f g : Seq R) :
    conv (φ ∘ f) (φ ∘ g) = φ ∘ conv f g := by
  ext i; simp [conv]

theorem times_map (s : R) (P Q : Four R) :
    times (φ s) (P.map φ) (Q.map φ) = (times s P Q).map φ := by
  simp only [Four.map,times,conv_map]
  congr 1 <;> ext i <;> simp [map_ofNat]

theorem divide_map (f g : Seq R) (n : ℕ) :
    divide (φ ∘ f) (φ ∘ g) n = φ ∘ divide f g n := by
  induction n with
  | zero => ext i; simp [divide]
  | succ n ih => ext i; simp [divide,ih]

theorem solve_map (f g : Seq R) :
    solve (φ ∘ f) (φ ∘ g) = φ ∘ solve f g := by
  ext i; simp [solve,divide_map]

theorem quotient_map (s : R) (P Q : Four R) :
    quotient (φ s) (P.map φ) (Q.map φ) = (quotient s P Q).map φ := by
  have e₁ (p q : Seq R) :
      (fun i => (φ ∘ p) i-(φ ∘ q) i) = φ ∘ (fun i => p i-q i) := by ext; simp
  have e₂ (p q r : Seq R) (t : R) :
      (fun i => (φ ∘ p) i-φ t*(φ ∘ q) i-(φ ∘ r) i) = φ ∘ (fun i => p i-t*q i-r i) := by
    ext; simp
  have e₃ (p q r u : Seq R) (t : R) :
      (fun i => (φ ∘ p) i-φ t*(φ ∘ q) i-φ t*(φ ∘ r) i-(φ ∘ u) i) =
        φ ∘ (fun i => p i-t*q i-t*r i-u i) := by ext; simp
  simp only [quotient,Four.map,conv_map,solve_map,e₁,e₂,e₃,← map_mul,← map_ofNat φ]

theorem read_map (f g : Seq R) (p : Params R) :
    read (φ ∘ f) (φ ∘ g) (p.map φ) =
      (φ (read f g p).1,φ (read f g p).2.1,φ (read f g p).2.2) := by
  simp only [read,series_map,show (p.map φ).s = φ p.s from rfl,times_map,quotient_map]
  rfl

theorem System.map (h : System f g p) : System (φ ∘ f) (φ ∘ g) (p.map φ) := by
  refine ⟨⟨fun i hi hi' => by rw [high_map,h.1.above i hi hi',map_zero],?_,?_⟩,?_⟩
  · rw [two_map,h.1.two,map_mul,map_ofNat]; rfl
  · rw [three_map,h.1.three,map_mul,map_ofNat]; rfl
  simp only [read_map,h.2,map_zero]

theorem of_map (hφ : Function.Injective φ) (h : System (φ ∘ f) (φ ∘ g) (p.map φ)) :
    System f g p := by
  refine ⟨⟨fun i hi hi' => hφ ?_,hφ ?_,hφ ?_⟩,?_⟩
  · rw [← high_map,h.1.above i hi hi',map_zero]
  · rw [← two_map,h.1.two,map_mul,map_ofNat]; rfl
  · rw [← three_map,h.1.three,map_mul,map_ofNat]; rfl
  have hh := h.2
  rw [read_map] at hh
  simp only [Prod.mk.injEq,map_eq_zero_iff φ hφ] at hh
  exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)

end J2.TwoForty.AtEleven
