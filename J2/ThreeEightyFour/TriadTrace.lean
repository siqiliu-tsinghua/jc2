module

public import J2.ThreeEightyFour.TriadInfinity
public import J2.LightJet.First

/-! # The two initial rows at a translated, ramified horizontal place -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

structure Place (K : Type*) where
  a : K
  z : K
  e : K

namespace Place
omit [CharZero K] [IsAlgClosed K]

def move (p : Place K) (P : Plane K) :=
  subst (x K) (shiftY 1 p.e) (center p.z P)

def window (p : Place K) (L : ℤ) (P : Plane K) :=
  zoom 3 2 (p.move (reindex (mixed 8 3) L 1 (translateX p.a P)))

/-- After X=a+t⁶ and Y=t⁻¹⁶(z+e t²+t³U), read the coefficients at d and d+1. -/
def Trace (p : Place K) (P : Plane K) (d : ℤ) (f g : K[X]) :=
  ∃ (L : ℤ) (i : ℕ) (R : Plane K), Bound (mixed 8 3) (translateX p.a P) L ∧
    (i:ℤ) = 2*L+d ∧ p.window L P = x K^i*R ∧ border R = f ∧ first R = g

variable {p : Place K} {L M d₁ d₂ : ℤ} {F G : K[X]}

theorem window_raise (h : Bound (mixed 8 3) (translateX p.a P) L) (hl : L ≤ M) :
    p.window M P = x K^(2*(M-L).toNat)*p.window L P := by
  simp only [window,h.reindex_raise hl,move,center,zoom,map_mul,map_pow,subst_x,pow_mul]

theorem Trace.raise (h : p.Trace P d₁ f g) :
    ∃ L : ℤ, ∀ M : ℤ, L ≤ M → ∃ (i : ℕ) (R : Plane K),
      Bound (mixed 8 3) (translateX p.a P) M ∧ (i:ℤ) = 2*M+d₁ ∧
      p.window M P = x K^i*R ∧ border R = f ∧ first R = g := by
  obtain ⟨L,i,R,hb,hi,he,hf,hg⟩ := h
  refine ⟨L,fun M hm => ⟨2*(M-L).toNat+i,R,hb.mono hm,by omega,?_,hf,hg⟩⟩
  rw [window_raise hb hm,he,pow_add,mul_assoc]

theorem Trace.unique (h : p.Trace P d₁ f g) (k : p.Trace P d₁ F G) : f = F ∧ g = G := by
  obtain ⟨L,hl⟩ := h.raise
  obtain ⟨M,hm⟩ := k.raise
  obtain ⟨i,R,_,hi,he,rfl,rfl⟩ := hl _ (le_max_left L M)
  obtain ⟨j,S,_,hj,hs,rfl,rfl⟩ := hm _ (le_max_right L M)
  have ht : i = j := by omega
  rw [ht,hs] at he
  rw [mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) he]
  exact ⟨rfl,rfl⟩

theorem Trace.sub (h : p.Trace P d₁ f g) (k : p.Trace Q d₁ F G) :
    p.Trace (P-Q) d₁ (f-F) (g-G) := by
  obtain ⟨L,hl⟩ := h.raise
  obtain ⟨M,hm⟩ := k.raise
  obtain ⟨i,R,hb,hi,he,rfl,rfl⟩ := hl _ (le_max_left L M)
  obtain ⟨j,S,ha,hj,hs,rfl,rfl⟩ := hm _ (le_max_right L M)
  refine ⟨max L M,i,R-S,by rw [map_sub]; exact hb.sub ha,hi,?_,map_sub _ _ _,by simp [first]⟩
  rw [show p.window (max L M) (P-Q) = p.window (max L M) P-p.window (max L M) Q
    by simp only [window,move,center,map_sub],he,hs,show j = i by omega,mul_sub]

theorem Trace.add (h : p.Trace P d₁ f g) (k : p.Trace Q d₁ F G) :
    p.Trace (P+Q) d₁ (f+F) (g+G) := by
  obtain ⟨L,hl⟩ := h.raise
  obtain ⟨M,hm⟩ := k.raise
  obtain ⟨i,R,hb,hi,he,rfl,rfl⟩ := hl _ (le_max_left L M)
  obtain ⟨j,S,ha,hj,hs,rfl,rfl⟩ := hm _ (le_max_right L M)
  refine ⟨max L M,i,R+S,by rw [map_add]; exact hb.add ha,hi,?_,map_add _ _ _,by simp [first]⟩
  rw [show p.window (max L M) (P+Q) = p.window (max L M) P+p.window (max L M) Q
    by simp only [window,move,center,map_add],he,hs,show j = i by omega,mul_add]

theorem Trace.mul (h : p.Trace P d₁ f g) (k : p.Trace Q d₂ F G) :
    p.Trace (P*Q) (d₁+d₂) (f*F) (g*F+f*G) := by
  obtain ⟨L,i,R,hb,hi,he,rfl,rfl⟩ := h
  obtain ⟨M,j,S,ha,hj,hs,rfl,rfl⟩ := k
  refine ⟨L+M,i+j,R*S,by rw [map_mul]; exact hb.mul ha,by omega,?_,map_mul _ _ _,LightJet.mul _ _⟩
  rw [show p.window (L+M) (P*Q) = p.window L P*p.window M Q by
    simp only [window,move,center,map_mul,hb.reindex_mul ha],he,hs,pow_add]
  ring

theorem Trace.lower (h : p.Trace P d₁ f g) (hd : d₂+2 ≤ d₁) :
    p.Trace P d₂ 0 0 := by
  obtain ⟨L,hl⟩ := h.raise
  obtain ⟨i,R,hb,hi,he,_,_⟩ := hl _ (le_max_left L (max 0 (-d₂)))
  let k := (d₁-d₂-2).toNat
  have hv : i = (2*max L (max 0 (-d₂))+d₂).toNat + (2+k) := by unfold k; omega
  refine ⟨max L (max 0 (-d₂)),(2*max L (max 0 (-d₂))+d₂).toNat,x K^2*(x K^k*R),hb,?_,?_,by simp,LightJet.padded _⟩
  · exact (show (((2*max L (max 0 (-d₂))+d₂).toNat:ℕ):ℤ) = _ by omega)
  rw [he,hv,pow_add,pow_add,mul_assoc,mul_assoc]

end Place

end J2.ThreeEightyFour.Triad
