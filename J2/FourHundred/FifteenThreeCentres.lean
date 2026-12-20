module

public import J2.FourHundred.FifteenThreeRoots
public import J2.Residue.Linear
import J2.Residue.Regular

/-! # Moment bounds for two moving centres -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {α β : K[X]}

abbrev Local (P Q : Plane K) (m : ℕ) (z : K) (G : Plane K) (i : ℕ) (v : K) : Prop :=
  Value (center z Q) (center z (G*P^2)) m 512 i v

structure Major (P Q : Plane K) (z : K) (H : Plane K) : Prop where
  lower : ∀ {p i : ℕ} {G : Plane K} {v : K}, p ≤ 10 → i ≤ 31 →
    Local P Q 75 z (H^p*G) i v → v ≠ 0 → 106+7*p ≤ 5*i
  extra : ∀ {p i : ℕ} {G : Plane K} {v : K}, p ≤ 7 → (border G).eval z = 0 →
    Local P Q 75 z (H^p*G) i v → v ≠ 0 → 106+7*p+5 ≤ 5*i
  sharp : ∀ {p i : ℕ}, (p = 2 ∧ i = 24 ∨ p = 7 ∧ i = 31) →
    Local P Q 75 z (H^p) i 0 → False

structure Minor (P Q : Plane K) (D : Plane K) : Prop where
  lower : ∀ {q i : ℕ} {G : Plane K} {v : K}, q ≤ 2 →
    Local P Q 25 0 (D^q*G) i v → v ≠ 0 → 24+4*q ≤ i
  extra : ∀ {G : Plane K} {v : K}, (border G).eval 0 = 0 →
    Local P Q 25 0 G 24 v → v = 0

omit [CharZero K] [IsAlgClosed K] in
theorem diff (hv : Local P Q m z G i v) (hw : Local P Q m z H i w) (a : K) :
    Local P Q m z (G-MvPolynomial.C a*H) i (v-a*w) := by
  have he := hv.add (hw.pad (-a) 0)
  simpa [Local,center,sub_eq_add_neg,add_mul,mul_assoc] using he

omit [CharZero K] [IsAlgClosed K] in
theorem move (hv : Local P Q m z G i v) (hα : α.eval 0 = z) (hm : 0 < m) :
    Value (translateY α Q) (translateY α G*(translateY α P)^2) m 512 i v := by
  simpa only [map_mul,map_pow] using Axis.value_at hv hm hα

theorem Integral.major (h : Integral (center z P) (center z Q) U V f t) :
    ∃ α : K[X], α.eval 0 = z ∧ Major P Q z (moveY α) := by
  obtain ⟨u,hu,hu',hv'⟩ := Axis.path_move h.path
  let α := u+C t*X
  have he : translateY u (moveY α) = y K-MvPolynomial.C t*x K := by
    simp [translateY,moveY,α,subst_along]
    ring
  refine ⟨α,by simp [α,hu],?_,?_,?_⟩
  · intro p i G v hp _ hv hn
    have hw := move hv hu (by decide)
    rw [hu',hv',map_mul,map_pow,he] at hw
    exact h.lower hp (l:=0) (by decide) hw (by simp) hn
  · intro p i G v hp hg hv hn
    have hw := move hv hu (by decide)
    rw [hu',hv',map_mul,map_pow,he] at hw
    have hG : (border (translateY u G)).eval 0 = 0 := by
      rw [translateY,border_subst,map_add,border_y,border_along,hu]
      simpa using hg
    exact h.lower (by omega) (l:=1) (by decide) hw (zoom_at_zero hG le_rfl le_rfl) hn
  · intro p i hp hv
    have hw := move hv hu (by decide)
    rw [hu',hv',map_pow,he] at hw
    exact h.exact_term hp hw

theorem Pair.minor (h : Pair P Q f z J) :
    ∃ β : K[X], β.eval 0 = 0 ∧ Minor P Q (moveY β) := by
  obtain ⟨β,hβ,hp,hq⟩ := h.arc
  have h₁ : Bound (inward 4 1) (translateY β P) (-((4:ℤ)*↑(15:ℕ))) := hp
  have h₂ : Bound (inward 4 1) (translateY β Q) (-((4:ℤ)*↑(25:ℕ))) := hq
  have he : translateY β (moveY β) = y K := by simp [translateY,moveY,subst_along]
  refine ⟨β,hβ,?_,?_⟩
  · intro q i G v hq hv hn
    have hw := move hv hβ (by decide)
    rw [map_mul,map_pow,he] at hw
    have := power_min (a:=4) (b:=1) (by decide) (by decide) (by decide) h₁ h₂ hw hn (by omega)
    omega
  · intro G v hg hv
    have hw := move hv hβ (by decide)
    have hG : (border (translateY β G)).eval 0 = 0 := by rwa [translateY_border hβ]
    by_contra hn
    refine absurd (hw.zoom_min hn (by decide) (by decide) (by decide) h₂
      (n:=1+120) ?_ (by decide)) (by decide)
    have hz : zoom 4 1 (translateY β P) = x K^60*focus 4 1 15 (translateY β P) :=
      zoom_eq (m:=60) (by simpa using h₁)
    rw [map_mul,map_pow,hz,mul_pow,← pow_mul,pow_add]
    exact mul_dvd_mul (zoom_at_zero hG (by decide) (by decide)) (dvd_mul_right _ _)

end J2.FourHundred.FifteenThree
