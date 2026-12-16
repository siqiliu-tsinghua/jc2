module

public import J2.SevenNine.Square

/-! # Division in both light groups gives a polynomial in the quadratic coordinate -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

def dup := subst (x K) (y K^2)
def arg (u : Polynomial K) := x K^6*y K-along u
def rise (u : Polynomial K) := subst (x K) (arg u)
def pair (A B : Plane K) := dup A+y K*dup B

def Packed (u : Polynomial K) (n : ℕ) (P : Plane K) :=
  ∃ A B, P = pair A B ∧ x K^(6*n) ∣ rise u A ∧ x K^(6*n) ∣ rise u B

theorem Packed.add (h : Packed u n P) (g : Packed u n Q) : Packed u n (P+Q) := by
  obtain ⟨A,B,rfl,hA,hB⟩ := h
  obtain ⟨D,E,rfl,hD,hE⟩ := g
  refine ⟨A+D,B+E,?_,by rw [map_add]; exact dvd_add hA hD,
    by rw [map_add]; exact dvd_add hB hE⟩
  simp only [pair,map_add]; ring

theorem Packed.term (hj : n = j+k) (u f g : Polynomial K) :
    Packed u n (x K^(6*k)*((along f+along g*y K)*sqY u^j)) := by
  have hh (w : Polynomial K) :
      x K^(6*n) ∣ rise u (x K^(6*k)*(along w*(y K+along u)^j)) := by
    refine ⟨along w*y K^j,?_⟩
    simp only [rise,map_pow,map_mul,subst_x,subst_along,map_add,subst_y,arg,
      sub_add_cancel,mul_pow,← pow_mul]
    rw [hj,mul_add,pow_add]
    ring
  refine ⟨_,_,?_,hh f,hh g⟩
  simp only [pair,dup,map_pow,map_mul,subst_x,subst_along,map_add,subst_y,sqY]
  ring

theorem lower (h : Light.Good δ n P) (hs : Light.Good δ 1 (sqY u))
    (hj : j ≤ n) (hl : Low P (2*j)) : Packed u n P := by
  induction j generalizing P with
  | zero =>
    rw [Light.vanishes hl]
    exact ⟨0,0,by simp [pair],by simp,by simp⟩
  | succ j ih =>
    obtain ⟨f,g,T,_,_,ht,hl',e⟩ := h.strip hs (sqY_monic u)
      (k := n-j) (by omega : n = j+(n-j)) hl
    rw [e]
    exact (Packed.term (by omega : n = j+(n-j)) u f g).add (ih ht (by omega) hl')

theorem Tight.packed (h : Tight δ n P) (hs : Light.Good δ 1 (sqY u))
    (hp : MonicY P (2*n)) : Packed u n P := by
  have h₁ : Packed u n (sqY u^n) := by
    simpa using Packed.term (j := n) (k := 0) rfl u 1 0
  have hl : Low (P-sqY u^n) (2*n) := hp.sub (by simpa [mul_comm] using (sqY_monic u).pow n)
  have h₂ := lower (h.good.sub (hs.pow n)) hs le_rfl hl
  simpa using h₂.add h₁

end J2.SevenNine
